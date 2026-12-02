import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127826__k14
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
theorem isStrictAsc_tail {a : Nat} {l : List Nat} (h : isStrictAsc (a :: l) = true) : isStrictAsc l = true := by
  cases l with
  | nil => rfl
  | cons b rest => simp only [isStrictAsc, Bool.and_eq_true] at h; exact h.2
theorem isStrictAsc_cons_of_lt_all {a : Nat} {l : List Nat}
    (hlt : ∀ x ∈ l, a < x) (hl : isStrictAsc l = true) : isStrictAsc (a :: l) = true := by
  cases l with
  | nil => rfl
  | cons b rest =>
    have hab : a < b := hlt b (List.mem_cons_self ..)
    have hblt : Nat.blt a b = true := Nat.ble_eq_true_of_le hab
    simp [isStrictAsc, hblt, hl]
def maskWords : List Nat → Nat → List Nat
  | [], _ => []
  | w :: ws, m => if m == 0 then [] else if (m &&& 1) == 1 then w :: maskWords ws (m >>> 1) else maskWords ws (m >>> 1)
theorem maskWords_sub {ws : List Nat} {m : Nat} : ∀ x ∈ maskWords ws m, x ∈ ws := by
  induction ws generalizing m with
  | nil => intro x hx; cases hx
  | cons w ws ih =>
    intro x hx
    simp only [maskWords] at hx
    split at hx
    · cases hx
    · split at hx
      · cases List.mem_cons.mp hx with
        | inl h => subst h; exact List.mem_cons_self ..
        | inr h => exact List.mem_cons_of_mem w (ih x h)
      · exact List.mem_cons_of_mem w (ih x hx)
theorem maskWords_strictAsc {ws : List Nat} {m : Nat} (h : isStrictAsc ws = true) :
    isStrictAsc (maskWords ws m) = true := by
  induction ws generalizing m with
  | nil => rfl
  | cons w ws ih =>
    simp only [maskWords]
    split
    · rfl
    · split
      · apply isStrictAsc_cons_of_lt_all
        · intro x hx; exact isStrictAsc_lt_all h x (maskWords_sub x hx)
        · exact ih (isStrictAsc_tail h)
      · exact ih (isStrictAsc_tail h)
def full : Nat := 18446744073709551615
def target : Nat := 1528258993311474272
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
def rowLeB : List Nat → Nat → Nat → Bool
  | [], _, _ => true
  | w :: ws, r, q => (!w.testBit r || w.testBit q) && rowLeB ws r q
private theorem rowLeB_mem {ws : List Nat} {r q : Nat} (ok : rowLeB ws r q = true) :
    ∀ w ∈ ws, w.testBit r = true → w.testBit q = true := by
  induction ws with
  | nil => intro w hw; cases hw
  | cons u us ih =>
    simp only [rowLeB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at ok
    intro w hw hr
    cases List.mem_cons.mp hw with
    | inl eq =>
      subst eq
      cases ok.1 with
      | inl h => rw [h] at hr; cases hr
      | inr h => exact h
    | inr mem => exact ih ok.2 w mem hr
def chainB (d : Nat) (ws : List Nat) (r : Nat) : List Nat → Bool
  | [] => d.testBit r
  | q :: xs => d.testBit r && rowLeB ws r q && chainB d ws q xs
theorem rowLeB_sound {ws : List Nat} {r q : Nat} (ok : rowLeB ws r q = true) :
    RowLe ws.toFinset r q := by
  intro w hw hr
  exact rowLeB_mem ok w (List.mem_toFinset.mp hw) hr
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
def difTable : List Nat → List (Nat × Nat)
  | [] => []
  | w :: ws => (w, rows w ^^^ cols w) :: difTable ws
theorem difTable_eq (ws : List Nat) : difTable ws = ws.map (fun w => (w, rows w ^^^ cols w)) := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [difTable, ih]
def except (i : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | p :: ps => if p.1 == i then except i ps else p.2 ||| except i ps
def sensitive (ds : List (Nat × Nat)) (i : Nat) :=
  collapse 66 6 (pairTargets ^^^ (pairTargets &&& except i ds)) &&& full
private theorem inExcept {w i p val : Nat} {ds : List (Nat × Nat)} (mem : (w,val) ∈ ds)
    (ne : w ≠ i) (h : val.testBit p=true) : (except i ds).testBit p=true := by
  induction ds with
  | nil => cases mem
  | cons cur tail ih =>
    cases List.mem_cons.mp mem with
    | inl eq =>
      subst eq
      have hne : (w == i) = false := beq_false_of_ne ne
      simp [except, hne, Nat.testBit_or, h]
    | inr later =>
      simp only [except]
      split
      · exact ih later
      · simp only [Nat.testBit_or, Bool.or_eq_true]; exact Or.inr (ih later)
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
    have inside : (v,rows v ^^^ cols v)∈difTable ws := by
      rw [difTable_eq]; exact List.mem_map.mpr ⟨v,List.mem_toFinset.mp hv,rfl⟩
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
def sensList (ds : List (Nat × Nat)) : List Nat → List (Nat × Nat)
  | [] => []
  | w :: ws => (w, sensitive ds w) :: sensList ds ws
def allEdge (a : Nat × Nat) : List (Nat × Nat) → Bool
  | [] => true
  | b :: bs => sensorEdge a b && allEdge a bs
def allPairs : List (Nat × Nat) → Bool
  | [] => true
  | a :: rest => allEdge a rest && allPairs rest
private theorem allEdge_sound {a : Nat × Nat} {bs : List (Nat × Nat)} (h : allEdge a bs = true) :
    ∀ b ∈ bs, sensorEdge a b = true := by
  induction bs with
  | nil => intro b hb; cases hb
  | cons b bs ih =>
    simp only [allEdge, Bool.and_eq_true] at h
    intro x hx
    cases List.mem_cons.mp hx with
    | inl eq => subst eq; exact h.1
    | inr mem => exact ih h.2 x mem
private theorem mem_sensList {ds : List (Nat × Nat)} {vs : List Nat} {w : Nat} (hw : w ∈ vs) :
    (w, sensitive ds w) ∈ sensList ds vs := by
  induction vs with
  | nil => cases hw
  | cons v vs ih =>
    cases List.mem_cons.mp hw with
    | inl eq => subst eq; exact List.mem_cons_self ..
    | inr mem => exact List.mem_cons_of_mem _ (ih mem)
private theorem allPairs_sens {ds : List (Nat × Nat)} {vs : List Nat}
    (hord : isStrictAsc vs = true) (hp : allPairs (sensList ds vs) = true) :
    ∀ i ∈ vs, ∀ j ∈ vs, i < j → sensorEdge (i, sensitive ds i) (j, sensitive ds j) = true := by
  induction vs with
  | nil => intro i hi; cases hi
  | cons v vs ih =>
    simp only [sensList, allPairs, Bool.and_eq_true] at hp
    have hlt := isStrictAsc_lt_all hord
    intro i hi j hj hij
    cases List.mem_cons.mp hi with
    | inl ei =>
      subst ei
      cases List.mem_cons.mp hj with
      | inl ej => subst ej; omega
      | inr mj => exact allEdge_sound hp.1 _ (mem_sensList mj)
    | inr mi =>
      cases List.mem_cons.mp hj with
      | inl ej => subst ej; have := hlt i mi; omega
      | inr mj => exact ih (isStrictAsc_tail hord) hp.2 i mi j mj hij
def matrixCliqueM (ws : List Nat) (mask budget : Nat) : Bool :=
  let vs := maskWords ws mask
  isStrictAsc ws && Nat.blt (budget+2) (ws.length+vs.length) &&
    allPairs (sensList (difTable ws) vs)
theorem matrixCliqueM_sound {s : State} {mask : Nat}
    (pass : matrixCliqueM s.words mask s.bin = true) : ¬Possible full target s := by
  simp only [matrixCliqueM,Bool.and_eq_true] at pass
  obtain ⟨⟨ndb,highb⟩,hp⟩ := pass
  let vs := maskWords s.words mask
  have nd := isStrictAsc_nodup ndb
  have nvb : isStrictAsc vs = true := maskWords_strictAsc ndb
  have nv := isStrictAsc_nodup nvb
  have high : s.bin + 2 < s.words.length + vs.length := blt_lt highb
  have included : ∀ i ∈ vs, i ∈ s.words := maskWords_sub
  have covered := allPairs_sens nvb hp
  rintro ⟨b,u,hb,hu,run⟩
  obtain ⟨m,⟨c,small,proper⟩,fit⟩ := run.binRun.color
  have distinct {i j : Nat} (hi : i ∈ vs) (hj : j ∈ vs) (lt : i < j) : c i ≠ c j := by
    have edge := matrixEdge_sound (Nat.ne_of_lt lt) (covered i hi j hj lt)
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
def allBinatePairs : List (Nat × Nat) → Bool
  | [] => true
  | a :: rest => bothSigns a.1 a.2 && allEdge a rest && allBinatePairs rest
private theorem allBinatePairs_sens {ds : List (Nat × Nat)} {vs : List Nat}
    (hord : isStrictAsc vs = true) (hp : allBinatePairs (sensList ds vs) = true) :
    (∀ i ∈ vs, bothSigns i (sensitive ds i) = true) ∧
    (∀ i ∈ vs, ∀ j ∈ vs, i < j → sensorEdge (i, sensitive ds i) (j, sensitive ds j) = true) := by
  induction vs with
  | nil => exact ⟨(fun _ hi => nomatch hi), (fun _ hi => nomatch hi)⟩
  | cons v vs ih =>
    simp only [sensList, allBinatePairs, Bool.and_eq_true] at hp
    have hlt := isStrictAsc_lt_all hord
    have hsub := ih (isStrictAsc_tail hord) hp.2
    refine ⟨?_, ?_⟩
    · intro i hi
      cases List.mem_cons.mp hi with
      | inl ei => subst ei; exact hp.1.1
      | inr mi => exact hsub.1 i mi
    · intro i hi j hj hij
      cases List.mem_cons.mp hi with
      | inl ei =>
        subst ei
        cases List.mem_cons.mp hj with
        | inl ej => subst ej; omega
        | inr mj => exact allEdge_sound hp.1.2 _ (mem_sensList mj)
      | inr mi =>
        cases List.mem_cons.mp hj with
        | inl ej => subst ej; have := hlt i mi; omega
        | inr mj => exact hsub.2 i mi j mj hij
def binateCliqueM (ws : List Nat) (mask budget : Nat) : Bool :=
  let vs := maskWords ws mask
  (!vs.isEmpty) && isStrictAsc ws && Nat.blt (budget+1) (ws.length+vs.length) &&
    allBinatePairs (sensList (difTable ws) vs)
theorem binateCliqueM_false {s : State} {mask b m : Nat} {c : Nat → Nat}
    (bfit : b≤s.bin)
    (small : ∀ i∈s.words.toFinset, c i < m)
    (proper : ∀ i∈s.words.toFinset, ∀ j∈s.words.toFinset, Clash full target s.words.toFinset i j → c i ≠ c j)
    (marked : ∀ i∈s.words.toFinset, (∃ r q, Sense full target s.words.toFinset i r ∧
       Sense full target s.words.toFinset i q ∧ target.testBit r=target.testBit q ∧ i.testBit r ≠ i.testBit q) → 0<c i)
    (fit : m+s.words.toFinset.card≤b+2) (pass : binateCliqueM s.words mask s.bin=true) : False := by
  simp only [binateCliqueM,Bool.and_eq_true] at pass
  obtain ⟨⟨⟨neB,ndb⟩,highb⟩,hp⟩ := pass
  let vs := maskWords s.words mask
  have notEmpty := not_isEmpty_ne_nil neB
  have nd := isStrictAsc_nodup ndb
  have nvb : isStrictAsc vs = true := maskWords_strictAsc ndb
  have nv := isStrictAsc_nodup nvb
  have high : s.bin + 1 < s.words.length + vs.length := blt_lt highb
  have included : ∀ i ∈ vs, i ∈ s.words := maskWords_sub
  obtain ⟨hboth,hcov⟩ := allBinatePairs_sens nvb hp
  have used (i : Nat) (hi : i∈vs) : 0<c i :=
    marked _ (List.mem_toFinset.mpr (included _ hi)) (bothSigns_sound (hboth i hi))
  have distinct {i j : Nat} (hi : i∈vs) (hj : j∈vs) (lt : i<j) : c i ≠ c j := by
    have edge := matrixEdge_sound (Nat.ne_of_lt lt) (hcov i hi j hj lt)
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
theorem binateCliqueM_sound {s : State} {mask : Nat} (pass : binateCliqueM s.words mask s.bin=true) : ¬Possible full target s := by
  rintro ⟨b,u,fit,_,run⟩
  obtain ⟨m,c,small,apart,pos,total⟩ := run.binRun.markedColor
  exact binateCliqueM_false fit small apart pos total pass
end MorningSuffix.Matrix
namespace MorningSuffix
open SixInputPrefix PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem rootLimits {b u : Nat} (run : TwoRun full target b u roots.toFinset) : 10 ≤ b ∧ 2 ≤ u := by
  constructor
  · by_contra! small
    have cert : Matrix.binateCliqueM (rootState 9 u).words 31 (rootState 9 u).bin = true := by
      change Matrix.binateCliqueM roots 31 9 = true
      decide +kernel
    exact Matrix.binateCliqueM_sound cert ⟨b,u,by change b ≤ 9; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 32) (xs := [33, 37, 39]) run (by decide +kernel)
    have two : successiveDrops target 32 [33, 37, 39] = 2 := by decide +kernel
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
def p : List Nat → Nat := List.foldl (fun acc w => (acc <<< 64) ||| w) 0
structure Codebook where
  lengths : List Nat
  symbols : Array Nat
def extractRows : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => (v &&& 63) :: extractRows k (v >>> 6)
def packedHint (s : State) (code : Nat) : Bool :=
  let tag := code &&& 3
  if tag == 1 then
    Matrix.matrixCliqueM s.words (code >>> 2) s.bin
  else if tag == 3 then
    Matrix.binateCliqueM s.words (code >>> 2) s.bin
  else
    let rs := extractRows (2*(2^s.inv)) (code >>> 2)
    chainB full s.words (rs.headD 0) rs.tail && Nat.ble (2^s.inv) (successiveDrops target (rs.headD 0) rs.tail)
theorem packedHint_sound {s : State} {code : Nat} (pass : packedHint s code = true) : ¬Possible full target s := by
  unfold packedHint at pass
  dsimp only at pass
  split at pass
  · exact Matrix.matrixCliqueM_sound pass
  · split at pass
    · exact Matrix.binateCliqueM_sound pass
    · rintro ⟨b,u,_,ufit,run⟩
      obtain ⟨chain,high⟩ := Bool.and_eq_true_iff.mp pass
      have lo := ble_le high
      have hi := checked_chain_bound run chain
      have le : 2^u ≤ 2^s.inv := Nat.pow_le_pow_right (by decide) ufit
      omega
def eqListNat : List Nat → List Nat → Bool
  | [], [] => true
  | a :: as, b :: bs => a == b && eqListNat as bs
  | _, _ => false
theorem eqListNat_eq {xs ys : List Nat} (h : eqListNat xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => simp [eqListNat] at h
  | cons a as ih =>
    cases ys with
    | nil => simp [eqListNat] at h
    | cons b bs =>
      simp only [eqListNat, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, ih h.2]
def eqOptState (o : Option State) (t : State) : Bool :=
  match o with
  | none => false
  | some s => s.bin == t.bin && s.inv == t.inv && eqListNat s.words t.words
theorem eqOptState_eq {o : Option State} {t : State} (h : eqOptState o t = true) : o = some t := by
  cases o with
  | none => simp [eqOptState] at h
  | some s =>
    simp only [eqOptState, Bool.and_eq_true, beq_iff_eq] at h
    have hw := eqListNat_eq h.2
    cases s; cases t; simp_all
def edgesAux (syms : Array Nat) (next : Nat → Option State) (split ebits emask : Nat) : List State → Nat → Option Nat
  | [], s => some s
  | t :: ts, s =>
    if (s &&& 1) == 0 then
      if packedHint t (syms.getD ((s >>> 1) &&& 7) 0) then edgesAux syms next split ebits emask ts (s >>> 4) else none
    else if (s &&& 2) == 0 then
      if packedHint t (syms.getD (8 + ((s >>> 2) &&& 31)) 0) then edgesAux syms next split ebits emask ts (s >>> 7) else none
    else
      let r := s >>> 2
      let code := r &&& emask
      let tail := r >>> ebits
      if Nat.blt code split then
        if eqOptState (next code) t then edgesAux syms next split ebits emask ts tail else none
      else if packedHint t (syms.getD (40 + (code - split)) 0) then edgesAux syms next split ebits emask ts tail else none
theorem edgesAux_sound {syms next split ebits emask ts s rest} (later : ∀ i t, next i = some t → ¬Possible full target t)
    (ok : edgesAux syms next split ebits emask ts s = some rest) : ∀ t ∈ ts, ¬Possible full target t := by
  induction ts generalizing s with
  | nil => simp
  | cons t ts ih =>
    simp only [edgesAux] at ok
    split at ok
    · split at ok
      · rename_i hcut
        intro z hz
        cases List.mem_cons.mp hz with
        | inl h => subst h; exact packedHint_sound hcut
        | inr tail => exact ih ok _ tail
      · cases ok
    · split at ok
      · split at ok
        · rename_i hcut
          intro z hz
          cases List.mem_cons.mp hz with
          | inl h => subst h; exact packedHint_sound hcut
          | inr tail => exact ih ok _ tail
        · cases ok
      · split at ok
        · split at ok
          · rename_i hfound
            intro z hz
            cases List.mem_cons.mp hz with
            | inl h => subst h; exact later _ _ (eqOptState_eq hfound)
            | inr tail => exact ih ok _ tail
          · cases ok
        · split at ok
          · rename_i hcut
            intro z hz
            cases List.mem_cons.mp hz with
            | inl h => subst h; exact packedHint_sound hcut
            | inr tail => exact ih ok _ tail
          · cases ok
theorem rowOK_sound {syms next split ebits emask s code rest} (past : ∀ i t, next i = some t → ¬Possible full target t) (hnd : doneAt target s = false) (ok : edgesAux syms next split ebits emask (Fused.children s) code = some rest) : ¬Possible full target s := by
  intro run
  rcases Fused.complete run with terminal | ⟨t,mem,r⟩
  · rw [terminal] at hnd; cases hnd
  · exact edgesAux_sound past ok t mem r
end SixInputCompact
namespace SixInputCompact
open SixInputPrefix
def extras (dictionary : Array Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => if v == 0 then [] else dictionary.getD ((v &&& 511) - 1) 0 :: extras dictionary k (v >>> 9)
def decodeState (dict : Array Nat) (total code : Nat) : State :=
  let u := code &&& 7
  let xs := maskWords roots ((code >>> 3) &&& 63) ++ extras dict 5 (code >>> 9)
  ⟨xs.foldr insertWord [],total-u,u⟩
def SafeN (bank : Nat → Option State) (first len : Nat) :=
  ∀ i, first ≤ i → i < first+len → ∀ t, bank i = some t → ¬Possible full target t
theorem A {bank start a b} (x : SafeN bank start a) (y : SafeN bank (start+a) b) : SafeN bank start (a+b) := by
  intro i lo hi
  by_cases cut : i < start+a
  · exact x i lo cut
  · exact y i (by omega) (by omega)
theorem noNext (_i : Nat) (_t : State) (h : (none : Option State) = some _t) : ¬Possible full target _t := by contradiction
end SixInputCompact
namespace SixInputCompact
open SixInputPrefix MorningSuffix
def fieldsAt (pages : Array Nat) (width i : Nat) :=
  let word := pages.getD (i >>> 4) 0
  (word >>> (width * (i &&& 15))) &&& ((1 <<< width) - 1)
def pageBank (dict : Array Nat) (total n width : Nat) (pages : Array Nat) (i : Nat) : Option State :=
  if Nat.blt i n then some (decodeState dict total (fieldsAt pages width i)) else none
def chunkAux (syms : Array Nat) (bank next : Nat → Option State) (split ebits emask : Nat) : Nat → Nat → Nat → Bool
  | _, 0, _ => true
  | start, len+1, code =>
    match bank start with
    | none => false
    | some s =>
      if doneAt target s then false
      else match edgesAux syms next split ebits emask (Fused.children s) code with
      | none => false
      | some rest => chunkAux syms bank next split ebits emask (start+1) len rest
def chunk (book : Codebook) (bank next : Nat → Option State) (split ebits : Nat) (start len code : Nat) : Bool :=
  chunkAux book.symbols bank next split ebits ((1 <<< ebits) - 1) start len code
theorem chunkAuxSafe {syms bank next split ebits emask len start code}
    (later : ∀ i t, next i = some t → ¬Possible full target t)
    (pass : chunkAux syms bank next split ebits emask start len code = true) : SafeN bank start len := by
  induction len generalizing start code with
  | zero => intro i lo hi; omega
  | succ n ih =>
    simp only [chunkAux] at pass
    cases e : bank start with
    | none => simp [e] at pass
    | some t =>
      rw [e] at pass
      dsimp only at pass
      cases hnd : doneAt target t with
      | true => simp [hnd] at pass
      | false =>
        simp only [hnd, Bool.false_eq_true, ite_false] at pass
        cases he : edgesAux syms next split ebits emask (Fused.children t) code with
        | none => simp [he] at pass
        | some rest =>
          rw [he] at pass
          dsimp only at pass
          intro i lo hi z get
          by_cases eq : i=start
          · subst i
            rw [e] at get
            exact Option.some.inj get ▸ rowOK_sound later hnd he
          · exact ih pass _ (by omega) (by omega) _ get
theorem chunkSafe {book bank next split ebits len start code}
    (later : ∀ i t, next i = some t → ¬Possible full target t)
    (pass : chunk book bank next split ebits start len code = true) : SafeN bank start len :=
  chunkAuxSafe later pass
theorem pageAfter {dict total n width pages} (safe : SafeN (pageBank dict total n width pages) 0 n) :
    ∀ i t, pageBank dict total n width pages i = some t → ¬Possible full target t := by
  intro i t get
  by_cases h : Nat.blt i n = true
  · have hlt := blt_lt h
    exact safe i (by omega) (by omega) _ get
  · simp [pageBank,h] at get
end SixInputCompact
end Core

open Core Core.SixInputPrefix Core.SixInputCompact
namespace ExactFront
def book : Codebook := ⟨[], #[0xb,0x13,0x7,0x23,0x43,0xf,0x1b,0x83,0x33,0x17,0x2b,0x103,0x63,0x53,0x27,0x4b,0x93,0x8b,0xc3,0x47,0x183,0x113,0x1f,0x87,0x3b,0x123,0xa3,0x2796180,0x10b,0x73,0x203,0x37,0x2f,0x107,0x2ba6180,0x143,0x5b,0xb24114,0x4f,0x714180,0x8f,0x6b,0xe3,0x9b,0x3698714,0x1618414,0x1618714,0x714124,0xb24180,0x31c1060,0x67,0xb24860,0xcb,0xc7,0x3f,0x1c3,0x11b,0xd3,0xb3,0x303,0x388218,0x39a6180,0x11c1060,0x97,0x57,0x1924180,0x1924388,0x223,0x37d71c0,0x18b,0x39a6388,0x7b,0x193,0x1d14418,0x243,0x213,0x2388218,0x1d14718,0x17551c0,0xab,0x1e61924,0x133,0xa7,0xb24190,0xf3,0x1618080,0x7141a0,0x77,0x163,0x20b,0x283,0x10f,0x796180,0x187,0x1a3,0x23a6180,0x1d,0xb25960,0x3d,0xeb,0x1d34718,0x324180,0x19a6180,0x8d,0x1d551c0,0xcf,0x2ba71c0,0x5f,0x153,0x12b,0xf35d54,0xbb,0x8610c0,0x6f,0x9f,0x3ee1924,0x114490,0x718288,0x117,0x324114,0xdb,0x14b,0x1690414,0x3ef1d54,0x3688324,0x79b6d0,0x418288,0xb251c0,0xe7,0xba0860,0x79b6c8,0x1924114,0x1e60824,0x36a8b24,0xaaaba4,0x99,0x1248a0,0xa38c70,0x10608a0,0x3ea8b24,0x1155470,0x414124,0xd,0x716180,0x19a6388,0x279b6c8,0xaf,0x1755924,0x19610c0,0x2d,0xd7,0x124ba8,0xaa8b24,0xba8a38,0xc38a68,0x17d71c0,0x218490,0x1618288,0x1618324,0x1d71e68,0x1e68b24,0x21a6ba8,0x3dd71c0,0x218414,0x1d54718,0x1e71454,0x37d7180,0x59,0x124860,0x714490,0x1dd71c0,0x2ba6190,0x3796180,0x114418,0x1470c38,0x1d71618,0x279b6d0,0x3996388,0x7d,0x324190,0x1618b24,0xc5,0x127,0x19b,0xc35d54,0xf38a68,0x1714180,0x37d6388,0x39d71c0,0x4d,0xfb,0x403,0x3251c0,0x1924188,0x1b69618,0x1e38b24,0x1e71414,0xb7,0x383,0xb248a0,0x1755470,0x1914718,0x1755460,0x1b68a38,0x23a71c0,0x2b96180,0x36c9260,0x1e3,0x1660824,0x3996180,0x6d,0x7151c0,0x13c9260,0x1d34f38,0x7f,0x1d3,0x824114,0xc71454,0x1670414,0x1914388,0x1924ba8,0x1e38824,0x27961a0,0x33c9690,0x369a794,0x3d96180,0x13b,0x147,0x114718,0x324860,0x1268a38,0x1914418,0x33c9260,0x33c9618,0x36d1414,0x1b3,0xb14180,0xb26180,0xf34c70,0x13c9268,0x1754388,0x17571c0,0x19551c0,0x1d34c18,0x1e71924,0x95,0x9d,0x105,0x323,0x325960,0xc71e68,0x1661924,0x1d14180,0x1d34c38,0x1e60b24,0x2396180,0x27961c0,0x27d71c0,0x36d1454,0x39a6188,0x39a6ba8,0x3dd73c8,0x39,0x75,0x85,0x15b,0x16b,0x173,0x207,0x2c3,0x313,0x7141c0,0x718080,0xba8a68,0xf38a60,0x1471e38,0x1926388,0x2180060,0x3ea8324,0x3ef1924,0xcd,0xf7,0x119,0x233,0x343,0x218714,0x7551c0,0x1618314,0x1618490,0x1990418,0x1b68a18,0x1dd7160,0x2ba61c0,0x2ba8a60,0x37d6180,0x45,0x5d,0x79,0x318080,0x79b6c0,0xa610c0,0xba8a60,0x1618824,0x1914180,0x1924718,0x1d55618,0x1d70c18,0x2180018,0x27971c0,0x279a388,0x279b6c0,0x2ba5960,0x2ba8a38,0x33c9268,0x33d71c0,0x36d1460,0x36d71c0,0x19,0x89,0xa9,0xd9,0x263,0x314180,0x3a0860,0x418080,0x16551c0,0x1714124,0x17141a0,0x1755180,0x1924190,0x1d15618,0x1d553c8,0x1e38714,0x2ba6114,0x3690414,0x36c8324,0x3994718,0x3ee0b24,0xa5,0xbf,0xdf,0xef,0x111,0x131,0x1cb,0x253,0x2a3,0x124388,0x180018,0x1a0860,0x288324,0x28a3a4,0x314124,0x325154,0x718414,0x7196c8,0x7196d0,0xa39e70,0xb25154,0xb34c70,0xba8a18,0xc18288,0xf39e70,0x11d1470,0x1260824,0x1269e70,0x13c9618,0x13c9690,0x1460824,0x14d1688,0x1618114,0x16188a0,0x16a8b24,0x16c1060,0x16c9268,0x1754180,0x17554d0,0x1755618,0x1796180,0x1924318,0x1926180,0x1d55180,0x1d70418,0x1e68324,0x1e71d54,0x2194718,0x21a6388,0x239b6c0,0x2796188,0x2796190,0x2ba0860,0x2ba6388,0x2ba8a68,0x31c1618,0x3688314,0x3688b24,0x3698b24,0x36a8b14,0x36d1470,0x36e1924,0x39a6380,0x11f,0x18f,0x1c7,0x3196c0,0x324080,0x3241c0,0x3c1060,0x714080,0x714860,0x718860,0x718a60,0x754388,0x7543c0,0x79b690,0x8a2ba4,0xa69e70,0xb14418,0xb24080,0xb241c0,0xc38860,0xc38b24,0xf34c60,0xf38860,0x1060824,0x1155618,0x11c1068,0x13551c0,0x13cb6d0,0x1618024,0x1755060,0x1755160,0x1755188,0x17d6180,0x17d6388,0x1914318,0x1916388,0x1960080,0x19a6188,0x1b69e70,0x1d14124,0x1d141a0,0x1d14318,0x1d16388,0x1d54180,0x1d54388,0x1d70c38,0x1d71e60,0x1d90418,0x1d96180,0x1ea0824,0x2190418,0x21a6ba0,0x21c1060,0x2380018,0x23a5960,0x23a61c0,0x23c1060,0x23c9260,0x279b690,0x27d1414,0x27d6388,0x27d63c0,0x2ba8a18,0x37d7188,0x3996188,0x39a4388,0x39a61c0,0x39e31c0,0x3bea388,0x3dd6180,0x3dd6388,0x3dd7180,0x3dd73c0]⟩
def extraWords : Array Nat := #[0xff000000ff000000,0x5555555555555555,0xffffffffaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xeaeaeaeaeaeaeaea,0xffccffccffccffcc,0xf0f00000f0f00000,0xeeeeeeeeeeeeeeee,0xdddddddddddddddd,0xfff0fff0fff0fff0,0x3333333333333333,0x1515151515151515,0xffffccccffffcccc,0xaa00aa00aa00aa00,0xffffffffff000000,0x1111111111111111,0x33003300330033,0xffffffffc0c0c0c0,0xffffaaaaffffaaaa,0xffc0ffc0ffc0ffc0,0xf0f0f0f0f0f0f0f,0xffc00000ffc00000,0xaaa0aaa0aaa0aaa0,0xffff0000ffff,0xcccfcccfcccfcccf,0xffcc0000ffcc0000,0xff00ff00ff00ff,0xcccc0000cccc0000,0xffccccccffcccccc,0xf000f000f000f,0xc8c8c8c8c8c8c8c8,0xfaf0faf0faf0faf0,0x5555555500000000,0xe0e0e0e0e0e0e0e0,0xc8c0c8c0c8c0c8c0,0xff55ff55ff55ff55,0x33333300333333,0xfff0f0f0fff0f0f0,0xffaaaaaaffaaaaaa,0x3f003f003f003f,0xa0a0a0a0a0a0a0a0,0xaa88aa88aa88aa88,0xfafafafafafafafa,0xff00aa00ff00aa00,0xeac0eac0eac0eac0,0xfff00000fff00000,0x555f555f555f555f,0x50f050f050f050f,0xffffffffeaeaeaea,0xffffffff,0x3f3f3f3f3f3f3f3f,0xf5f5f5f5f5f5f5f5,0xffffff00ffffff,0x153f153f153f153f,0x8888888888888888,0x5577557755775577,0xaaaa0000aaaa0000,0xfcfcfcfcfcfcfcfc,0x5555000055550000,0xeecceecceecceecc,0x505050505050505,0xf000f000f000f000,0xfafaaaaafafaaaaa,0xff88ff88ff88ff88,0xffff3333ffff3333,0x55555500555555,0x2222222222222222,0xeae0eae0eae0eae0,0xffffffffffaaaaaa,0xff555555ff000000,0xff555555ff555555,0xffffffffe0e0e0e0,0xffffffffffff0000,0xeeeeaaaaeeeeaaaa,0xfffff0f0fffff0f0,0xffffff00ffffff00,0xffffffffc8c8c8c8,0xffffffffffc00000,0x55555555,0x5050505050505050,0xff00ff00ff000000,0x1133113311331133,0x3030303030303030,0xeaeaaaaaeaeaaaaa,0xfafa0000fafa0000,0xffeeaaaaffeeaaaa,0xffffffffc8c0c8c0,0x333300003333,0xaa80aa80aa80aa80,0xee00ee00ee00ee00,0xf1f1f1f1f1f1f1f1,0xffc0c0c0ffc0c0c0,0xffddffddffddffdd,0xffeaaaaaffeaaaaa,0x505555505055555,0x1515555515155555,0x4444444444444444,0xeeeecccceeeecccc,0xf0f0c0c0f0f0c0c0,0xff550000ff550000,0xffa0ffa0ffa0ffa0,0xffffc0c0ffffc0c0,0xcccc0000cccc,0x77007700770077,0xf0f00000f0f0000,0x151f151f151f151f,0x3333000033330000,0x55ff55ff55ff55ff,0xccc0ccc0ccc0ccc0,0xf0f0fffff0f0ffff,0xffff0033ffff0033,0xfffffffff0f0f0f0,0x11555500115555,0x1111555511115555,0xf0f0a0a0f0f0a0a0,0xff0f000fff0f000f,0xffffffffcccccccc,0x22002200220022,0x5f005f005f005f,0xf0fffff0f0fffff,0x557f557f557f557f,0xc0c00000c0c00000,0xcc00cc00cc00cc00,0xcccc8888cccc8888,0xcdcfcdcfcdcfcdcf,0xcfcfcfcfcfcfcfcf,0xd5d5d5d5d5d5d5d5,0xea00ea00ea00ea00,0xeaea0000eaea0000,0xf0c00000f0c00000,0xf0c0c0c0f0c0c0c0,0xf0c0f0c0f0c0f0c0,0xff15ff15ff15ff15,0xffaaffaaffaaffaa,0xffffffffaa00aa00,0xffffffffaaa0aaa0,0x15555500155555,0xf000f000f000f0,0x3330333033303330,0x3333ffff3333ffff,0xaaaaeeeeaaaaeeee,0xc0c0ffffc0c0ffff,0xc8cac8cac8cac8ca,0xccccffffccccffff,0xdddfdddfdddfdddf,0xecececececececec,0xf0f0f0f0c0c0c0c0,0xfafaf0f0fafaf0f0,0xff00c000ff00c000,0xff00ff00aa00aa00,0xff0fff0fff0fff0f,0xff880000ff880000,0xff888888ff888888,0xffc8c8c8ffc8c8c8,0xffccffccff88ff88,0x33003300770077,0x55005500550055,0x1515151500000000,0x5555111155551111,0x5555555540404040,0xccccc0c0ccccc0c0,0xccccccccc0c0c0c0,0xcccf0000cccf0000,0xcccf000fcccf000f,0xd5d5d5d5c0c0c0c0,0xdddd0000dddd0000,0xe0c0e0c0e0c0e0c0,0xeaeac0c0eaeac0c0,0xeeee0000eeee0000,0xff00ea00ff00ea00,0xff11ff11ff11ff11,0xffccaa88ffccaa88,0xffff000fffff000f,0xffffffffeaeaaaaa,0x22222200222222,0x33557700335577,0x37373700373737,0x5f555f005f555f,0x77777700777777,0x1111333311113333,0x3f3f00003f3f0000,0x4040404040404040,0x888a888a888a888a,0xcccccccc88888888,0xccccccccc8c8c8c8,0xcccccccccccc0000,0xdddddddd00000000,0xf0000000f0000000,0xf0f0f0f0a0a0a0a0,0xfafac8c8fafac8c8,0xfcccfcccfcccfccc,0xffa0aaa0ffa0aaa0,0xffc8ffc8ffc8ffc8,0xffddddddffdddddd,0xfff5fff5fff5fff5,0xfffcfffcfffcfffc,0xffff5555ffff5555,0xffffc8c8ffffc8c8,0x3f3f3f3f,0x3000300030003,0xa000a000a000a,0xf000f005f005f,0xf000f050f050f,0xf000f555f555f,0x33003300220022,0x33003311331133,0x33003355775577,0x505373705053737,0x1113111311131113,0x111f111f111f111f,0x1537153715371537,0x153f153f00000000,0x5050000050500000,0x5555555544444444,0x5555555555550000,0x5555777755557777,0x555f555f00000000,0x5577557700000000,0x55f555f555f555f5,0x888f888f888f888f,0xa8a8a8a8a8a8a8a8,0xaa000000aa000000,0xaa0aaa0aaa0aaa0a,0xaaa8aaa8aaa8aaa8,0xaaaa8888aaaa8888,0xaaaaaa00aaaaaa00,0xaaafaaafaaafaaaf,0xccceccceccceccce,0xd0d0d0d0d0d0d0d0,0xdddd1111dddd1111,0xdddd5555dddd5555,0xe0e0eeeee0e0eeee,0xeac8eac8eac8eac8,0xeee0eee0eee0eee0,0xeeeceeeceeeceeec,0xeeefaaaaeeefaaaa,0xeeefeeefeeefeeef,0xf0500000f0500000,0xf0c0e0c0f0c0e0c0,0xf1f11111f1f11111,0xfaf8faf8faf8faf8,0xfdfdfdfdfdfdfdfd,0xff150000ff150000,0xff151515ff000000,0xff5f555fff5f555f,0xffcc0000ff880000,0xffcceeccffcceecc,0xffccffccaa88aa88,0xffccffcceecceecc,0xffdd0000ffdd0000,0xfff0fff0aaa0aaa0,0xfff0fff0faf0faf0,0xfff0fff0ffa0ffa0,0xfff5fff5aaa0aaa0,0xffff0000aaaa0000,0xffff1111ffff1111,0xffff1515ffff1515,0xffffcccceeeecccc,0xffffeaeaffffeaea,0xffffffffaa88aa88,0xffffffffeac0eac0,0xf000f000a000a,0x33113300331133,0x33333300777777,0x505050515151515,0x507050705070507,0x515555505155555,0x537373705373737,0x537557705375577,0x1111111115151515,0x1111151511111515,0x1113555f1113555f,0x111f555f111f555f,0x1515000015150000,0x1515153f1515153f,0x1517151715171517,0x1f1f11111f1f1111,0x5070507050705070,0x5555555550505050,0x5557555755575557,0x5577777755777777,0xaa888888aa888888,0xaaaaa0a0aaaaa0a0,0xaabbaabbaabbaabb,0xbfbfbfbfaaaaaaaa,0xcccccccccccc8888,0xcccfcccfccceccce,0xcccfcccfcdcfcdcf,0xccddddddccdddddd,0xd1d1d1d1d1d1d1d1,0xeac0c0c0eac0c0c0,0xeae8eae8eae8eae8,0xeaeaeac0eaeaeac0,0xeee0aaa0eee0aaa0,0xeeecaaa0eeecaaa0,0xeeeee0e0eeeee0e0,0xeeeeeaeaeeeeeaea,0xeeeeeeeeeaeaeaea,0xf050f050f050f050,0xf5555555f5555555,0xf555f555f555f555,0xfac8aa88fac8aa88,0xfac8c8c8fac8c8c8,0xfaeaaaaafaeaaaaa,0xfafafafaeaeaeaea,0xfcfcfcfcecececec,0xff110000ff110000,0xff111111ff111111,0xff151515ff151515,0xffccccccff888888,0xffccffccffc8ffc8,0xffddddddff000000,0xffe0aaa0ffe0aaa0,0xffff4444ffff4444,0xffffddddffffdddd,0xfffff0f0fafaf0f0,0xffffffff40404040,0xffffffffc8cac8ca,0xffffffffeae0eae0,0xfffffffffafafafa,0xffffffffffffaaaa]
def p10u3d0 := pageBank extraWords 13 1 9 #[0x1fb]
def p10u3d1 := pageBank extraWords 12 21 15 #[p [0x2bf637ecefd8,0x9fb23f793e98fd31,0x7a6ff4dee95fd2bd,0xa2ff45fa82fd05f2],p [0x6f,0xb07f63fedcfd9bfb]]
def p10u3d2 := pageBank extraWords 11 143 26 #[p [0x20c7e40,0x837f9020afe40817,0xf90205fa40405f20,0x7017c87005f20d01,0x7c82805f206017c8,0x1005f209017c8081,0x7f10205f840005f9],p [0x4105fa82,0x817ea0e05fa82ca7,0xea0b21fa80c04f20,0x1017e81c05fa1c01,0x7e83405fa0a017e8,0x1805fa0e017c8100,0x5fa08017c80013fa],p [0x105fe87,0x17ea0d05fa800d7,0xfa0020fe81817ea0,0xe05fe81017ea0029,0xfe82017ea0021fe8,0x2c37f90305ba8041,0x7ea0705fa82cd7ea],p [0x4bfe81,0x2bda080afe800fd,0xfa150dfe40c2ada0,0x10af68702bda0d0a,0xf6854d3da060af68,0x382bda970af68202,0xbda7e0af680c16fa],p [0x457e82,0x37fa030dae81c37,0xba1c0dee83437ba0,0x40dee86d15ba080d,0xee80c2afa010afe8,0x1c2bda0d0afe800d,0x3fa0a0af68382bfa],p [0x30c1e82,0x8317a060c5e83831,0x7a040c5e9b8317a0,0x80c5e860cf7a900c,0x5e80c36fa010dee8,0x1c37fa0a0dee8183,0x7ba0e0dee81037fa],p [0xa193e81,0x864fa0e193e81064,0xfa08193e80c30fa0,0x10c5e81c317a1c0c,0x5e834317a060c7e8,0x1031fa00377e8203,0x1fa0033fe80121fa],p [0x157ec0,0x23fa00367e80024,0xfb03023ec0409fb0,0xd027ac101dfb0002,0xfec0067fa01047ec,0x21fa01193e81c6,0x4fa1c193e83464fa],p [0x9efa0300bec006b,0xfa0303bec040f7b0,0x3c7e80c38fb0046,0x7e80c1afb002c7e8,0xc14fb000bfec003,0xdfa03033ec1803bb]]
def p10u3d3 := pageBank extraWords 10 280 34 #[p [0x120205f8,0x4080817e10e0205f,0x84102cd7e1820205,0xf84500817e1040b2,0x9f84102c21e10001,0x17e4001c05f9001,0xc017e4003405f900,0xa017e4001805f90,0x4017e4000013f9],p [0x40b21f8,0x4081c05720002467,0xc4300405b2001201,0x3c8081005f21a040,0x1788000867f10209,0x17c8481005e2000,0x221fc4080817f138,0x205f84680817e10,0xc0205f84200817e1],p [0x41017e,0x4300817e91c0205f,0xc4200817e9000229,0xfe4400817e100090,0x5fa4000021f90602,0x5b84080817e90e0,0x205fa4102cd7e982,0x205fa4500817e91,0xc0205f84102ca7e9],p [0xe020dfe,0x4200837f90002457,0xe4002437f902020a,0xfe468082bf900023,0x4fe450082bd90097,0x17e400242bf9007,0xe017e4180816f102,0x205fe4e00817e91,0xa0205fa40008d7f9],p [0x80e017c,0x8001405f2000219f,0xe4082005f2000104,0xfe8002409ea02020,0xc5e4380831791a02,0xc5e4300831f9080,0x20c7e401b805f910,0x20c7c4002431f90,0x233fe4024005f9],p [0x23c7e,0x4187004f20002467,0xe4183404f200022c,0x7e4182804f200170,0x17c800083df90606,0x13c8300405ba002,0xa017c8000823f900,0x12013e8181004f20,0x204017e8681005ea],p [0x60705ba,0x8081c176a060b35b,0xa8190416ea820105,0xda8182816ea00170,0x5fa8000117ea006c,0x5fa4182ca6ea020,0xb21fa8014c87ea06,0x1013c800086bf90,0x607013c8081c057a],p [0x2a05fa,0x801b017f9001205b,0xa8181016ea020405,0xfa8203817ea00050,0x5fa8000ca6fa0208,0x5fa8000487fa000,0x421fa8182c36f902,0xb0dee4010c37f90,0x8fe4180416ea],p [0xc010ae6,0x800a82bda06970ab,0x68037c2bda02080a,0xf684054d3da067e0,0xab68180416fa000b,0x1afe4187016ea060,0xd05ba8000cd6fa00,0x320be80104037a0,0x60605ba8300417aa],p [0x80e0af6,0x800142bda02080af,0xe80020d3fa00100a,0xfe4000cfcfa06150,0xdbe4085437b90815,0xdf64405437f9000,0xf7e418042ada06,0x1c0ab6818342ada0,0x61534b6818182ada],p [0x61b452e,0x818042afa06070ab,0x68081c2b5a060d0a,0xbe80054b1f900033,0x4be818282ada0017,0xaf6801b02bf9000,0x34bbe80001bffa00,0x120ab6818102ada0,0x2040af6868102bca],p [0x120dbe,0x8181036fa02040de,0xe8203837ba00050d,0xfe800cc37f900034,0x53e8082037ba0010,0xdfe4181c36ba061,0xc0dae8183436ba00,0x120dae8181036ba1,0xa040dea8001437ba],p [0x6040c1e,0x82038317a00050c5,0xe80238317a066e0c,0x1eb7020317a06183,0x39e80234317a0690,0xc1e8180436ba060,0x70dbe8081c373a06,0xa0dae8005c37ba0,0x6060dae800a837ba],p [0x1a040c5a,0x8001431fa0000477,0xe8000cdcfa02080c,0x5e801b811fa00100,0xc7e4000ccefa0001,0x33de800011bfa000,0x3483e81828307a00,0x170c5e81818307a0,0x2a0c5e80048307a],p [0xc01192e,0x800a864fa0204193,0xe8681064ea080e19,0x3e8001464fa02081,0x93e81804307a0607,0xc1e81870307a060,0xd0c1e8181830fa0c,0x10c4e8004431f90,0x6040c3e80810317a],p [0x41afe,0x8183408eb00042c7,0xa800005bfb000436,0x7e800040bfb00000,0x67e8000c66fa0001,0x19fe8003467ea000,0x5afe8003867fa00,0x81afe8000421fa0,0x207191e8005c64fa],p [0x3463e,0x800349efa00032c3,0xe800289efa000017,0xfe8000c3cfa00000,0xcfa800189efa0606,0xaec00186bba000,0x1c7e8000c22fa00,0x108ee800018efa0,0x427be8180408fb],p [0x1,0x27be8000c6afa000,0x727be818040e7b00,0x71ade8000cf0fa0,0x13c5e800709efa]]
def p10u3d4 := pageBank extraWords 9 172 43 #[p [0x120102dc20,0x4080205f84082404,0xbf0810380817610,0x24f82fc3040202,0x5d840000048bf08,0x10102c21e1000103,0x80af2000017017c4,0x180202dc800004,0x804f900010200bf2,0x1a04017a400000,0x209fc800002409e9],p [0x2070102ed20,0xc040b35b84190404,0xb70c10080817690,0x60a0102dc2002e02,0x5f840000048bf48,0x30102ca6e1020205,0x90fc200045321f84,0x40433f8800680,0x867e10009010cfc2,0x20221fc400100,0x443f0860080817a1],p [0x27ff20,0x8201015e4181804,0xb70860080817a90,0x2a0102fc2002402,0x5ba41810040b708,0x10200817e9080e01,0x2fc2000a0205f84,0x820040bf0800082,0x417e900000494fd2,0x1087e418040,0x40b70830380816e1],p [0xc0101062720,0x408020c5e4681004,0x18b4800280831f10,0x4700bf2041002,0xc5c400240818f48,0x808cf79000046,0x80be20024020dbe4,0xdbfc800b80,0x82bd10000049fbd2,0xc020205bc418700,0x40b70830680816e1],p [0xe3f20,0x263be4180408,0x27900020086bf90,0x60d02009c4000802,0x2c7a400005a02f90,0x81405f2000301,0xcde200020219fe4,0x340433f4800000,0x96bf9000e010cfe2,0x67e400001,0x235fc800002467e9],p [0x12186f720,0x308be4000002,0x11dc830081c166a0,0x6410082cd400002f,0x5fa40000068b750,0x33e9060103,0x808e4000e021ade4,0x40478bc800180,0x918f100000c80bd2,0x17fe418180,0x20259000080823b9],p [0x1879f20,0xc0c010aa68000070,0x15ec800036c2bd90,0x3058d5f2000641,0x9e81818020b550,0xe017e9060102,0x2dd400080b1afa4,0x5a0bf500021b,0x17e900010282fd4,0x100b1afa400008,0x635fc830082c36b9],p [0x60d0206d540,0xc02070a968000c2a,0x587c83008102ada0,0x60d0205594000815,0x2c72400005a15ed0,0x21b02bd9000102,0x857b40002100afe4,0x2069fc830085,0x436b906040a86db2,0x408150de6400142,0xa1bec810405437b9],p [0x1a39f40,0x747e80000dc,0x10fc8001804ce7a0,0xa36f4000038,0xc5e400005a18bd0,0x1a38307a000074,0x62f40c02070d8e8,0x1804081b5d00000b,0x437ba00010286f74,0xc0dfe4000c6,0x61b7c80008cc37b9],p [0x28d7f40,0x1067e8000c02,0x337d000183466ea0,0x1ad5f400006c,0x19fe400002035fc8,0xb464fa000102,0x8c9f400000c193e4,0x181802181d000184,0x430f9060102060f4,0xc1a040c1a800040,0xa18bd000003031f9],p [0x10393cf4000607,0x1a9e8000c02783d0,0xc32ea000600,0x93d740006061aae8,0xc02115d000081,0x9efa0003020d5f4,0x1a0427ba8000c0,0x8587500000006dfa]]
def p10u3d5 := pageBank extraWords 8 29 47 #[p [0x30084572,0x30cba40180,0x4043378803068086,0x6e10000000833f20,0x40a020c5c400005,0x1a02b8800000053f,0x79c0c010102d4380,0x4080205b84000b40,0x40bf08010280817e,0x1c02070102cc3904,0x202059840000c04,0x8b708010127c1761],p [0x306,0xbf900000000dbf20,0x36193e400004,0x18327c8000083031,0x79000001b062f200,0xc02330dae4018102,0xa5864800000022bf,0x9c02040a86d32004,0xa150de640181016,0x35748000282c6be9]]
def p11u2d0 := pageBank extraWords 13 1 9 #[0x1fa]
def p11u2d1 := pageBank extraWords 12 26 17 #[p [0xdfd,0x1cfe84ff47dfa0af,0xd3dfe81bf41dfa86,0xfd027e8ebf453fa2,0xbfd1bfe823f405f9],p [0x127f4e1fa75,0xfd01fe80df403fa4,0xcfd03fe92ff439fa]]
def p11u2d2 := pageBank extraWords 11 235 27 #[p [0x300bf20e017,0xe44802fc80049f90,0x200bf23a017e4520,0x2fc8ac05f901143f,0x234017e40034fc8d,0xc05f90400bf20230,0xfe41202fc80013f9],p [0x1809f20210b,0xe400217c80405f92,0x600bf207017e4960,0x2fc87005f90680bf,0x239017e42602fc80,0x877f96280bf23e01,0x7e41402fc9ec05f9],p [0x416bf406047,0xe8100efd02045fa0,0x8bf40811768002,0x2ed02009fa1d023f,0x40814fe85608fd02,0x21f900043f24901,0x7e4e002fc9d405f9],p [0x10374041bf,0xa89208fd1c011fa0,0x1821f401047e8980,0x8fd01c11fa25823f,0x40854fe8101cfd03,0x411fa040e7f41304,0x7e87c08fd02811fa],p [0x24bf40315b,0xe8022bfd000abfa0,0x68aff42b1cfe8142,0xbed0ac1dfa0007ff,0x4000ffa8003dfc80,0xc6efa008dff40a1b,0xfe81c37fd00081fa],p [0x43013f405027,0xe80005fd00c74fa0,0x8ebf400627e8740,0xefd001bbfa1d013b,0x40314be80229fd03,0x453fa098a7f40e14,0xfe80065fd01053da],p [0x6813d4003d7,0xe8cc04fd000cdfa0,0x20e7f413027e87c0,0x4fd02809fa05013b,0x47b027a80c04fd05,0x9fa00053f41402,0x6e80014dd0101dfa],p [0x83b43c077,0xe8003cfd2180ffa0,0x321b74004efe4920,0x4fd00025fa09011f,0x400093e80604fd00,0xc08fa00813f44c02,0x7e89604fd03409fa],p [0x501b740608f,0xe40011fc9d41dfa0,0x1839f487073e8020,0xedd01c1dfa0683bf,0x413077e800defd02,0x81dfa0303bf42007,0x7e80020fd0801dda],p [0x2481bf403037,0xe806067d01835fa0,0x6bf4060d5e8001,0xabd01803fa030077,0x40603fe80c1cfd01,0x873fa0981bf40042,0x7e80c2afd00055fa],p [0x2fff403057,0xe8060a7d0005dfa0,0x50baf400175e8140,0x1fd02803ba05073f,0x40a1cfe8146df502,0x82ffa0005ff40a0f,0x7e4001efc80cf6fa],p [0x18ff40070f,0xe81a01fd0340ffa0,0x18e5f4004a7e8006,0x2fd00c26fa000b3f,0x400166e80073fd00,0xf9fa09806f40d09,0xde8063e7d01c7dfa],p [0x181df40103f,0xe80207bd01d79fa0,0xfff40325be800a,0x1fd00237fa01873f,0x4030e3e8021cbd12,0x839fa0012bf40306,0xfe8060d7d034c7fa],p [0xa000df4035c3,0xe81e017d0001efa3,0xa807f40300fe8060,0x17d09803fa0009bf,0x41d00fe8001dfd09,0xc03fa0009ff40326,0x3e800e2fd00c0ffa],p [0x28fe800b,0xafd00145fa0024ff,0x4703abe892037d1c,0x6fa01bfdf54101,0xbe806967d00d7afa]]
def p11u2d3 := pageBank extraWords 10 742 35 #[p [0x48e7f2001,0x304fe4007c09fc80,0x2813f9002e827f2,0x2efe4000c09f,0xc800241df90004b9,0x7f200f204fe40012,0x4fc8002409e9001,0xd027f2000914fe40,0x5609fc8002013e9],p [0x90200bd2000,0x9287e4006809fc80,0x24c3e90024827f2,0x7004fe40012bb7,0xc8000c12f9000082,0x7f2004c04fe4000e,0x9fc8012c13f9000,0x4a9bf2013b04fe40,0x121cfc8003413f9],p [0x1100bf2002,0x201764006808fc80,0x84c2f90101187f2,0x13a017e4004861f,0xc800096df9000488,0x5f20209017e4014c,0x2fc8002477f9006,0x2827f2005d017e40,0x4809fc8039405f9],p [0x8d3f2000,0xd1a7e4006839fc80,0x187f9001a03bf2,0x3402764006e217,0xc808dc05f9002000,0xbf20040016e40048,0x37fc820dc05e9000,0x27f2000810be40,0x41002fc8009011f9],p [0x11580bf2005,0x5017e4345602fc85,0xac05d9000f80bf2,0x1f017a40042507,0xc80808a1f90d0114,0x3f200026afe42804,0x50ec808d005f9001,0xa0eff200c3017e4d,0x802ec8000c68f9],p [0xa00b72080,0xe017e4900802fc80,0x9009f9000280bf2,0x7f027e400007ff,0xc808e805f9006200,0xbf27404017640052,0x217c808a405f90e1,0x480be20065017e41,0x5202ec8024805f9],p [0xd0200bd2007,0xa017e5980802fc80,0x19805f9041c80bf2,0x2604017e410043bf,0xce281005f93e0200,0xbf21404017e42808,0x2ecbd81005e9060,0x200bf22804017e40,0x2802fc8a01005b9],p [0x9580bf2000,0x3123e4004801dc80,0x900ff90009893f2,0x9204017e4002402f,0xc8901004f9000900,0x9f20604013e41004,0x217c8001042f9010,0x200bf29804017e52,0xc0802fc8681005f9],p [0x130300bf20c0,0x21dfe4010802fc80,0xa805f90a0300b72,0xe10be4041c02d,0xc8383805f9001000,0xbf20020017640078,0x2fc8019005f9003,0x200af24801016e49,0xe02fc8009077f9],p [0xa3680bd2141,0x7017c4002e02fc80,0x5c05f1490300bf2,0x606013e41804217,0xc8001842f9060d00,0xbf2001a017e41834,0x2bc800680579060,0x80bf20c01016e41,0x80e02fc8307005f9],p [0xd0980af2002,0x11dbe404043bbc86,0x8087779071f00bf2,0xbf017e400012df,0xc8182804f90a0108,0x5f2000a10be4005c,0x2fc850b80579001,0x700af21401017e42,0x80202dc8507005f9],p [0x39ff2060,0xd013e43404217c80,0x3442f90d3180bf2,0x63017e4340202f,0xc8681c05f9001c88,0x5f20094017e400c4,0x2fc800b005f9001,0x600b720073017e40,0xf802fc898040579],p [0xe80bf2004,0x700fe4000047fc81,0x81c04f90701085f2,0x710be4040e02f,0xc8081c0579075e00,0xbf2003f017e40142,0x2fc8187004f91c0,0x1085f2001c10be40,0x43802bc8039c39f9],p [0x5d00bf2000,0x6bfe4014402fc80,0x22ff9004980bf2,0x6b7e5c0ea027,0xc8780404f9000780,0x9f2ea01017e40c02,0x27c8080842f9000,0x885f24c01017e40,0x4c02fc8e80405f9],p [0x1c843f2001,0x3087e4020010fc80,0xf821f90005043f2,0x6087e4001c10f,0xc802ac21f9000204,0x3f2003a087e40052,0x10fc800ac21f9002,0xd843f2005b087640,0x1210f48014405f9],p [0x54843f2005,0xa087e4015608fc80,0x8821f90011043b2,0x5b047e400b608e,0xc8012421f9003804,0x3f20003083e40002,0x10fc8013021f9000,0x3843f2004b087e40,0x3810fc8003421f9],p [0x10408bb4005,0xa117680090226d00,0xc44da000088bb4,0x131176800440ee,0xd0001445da000902,0x1f40208027e83410,0x4f5008ac11fa002,0xa823f4000002fe80,0x103dfc8082021f9],p [0xd022f40c0,0x1046e8010808fd00,0x2023f9010403b74,0x20047e8004008e,0xd0012010fa010408,0xbf4005a117e80000,0x487d0000c44fa000,0x88bf40013117e80,0x440efd2402044da],p [0x103822f4003,0xf047c8000128fd00,0x821537a0104072f4,0x94047e8005808f,0xd000b011ba130082,0x2f4002e047e8005c,0x8bd0500411ba000,0x3abf400080f7e40,0x4105add0006811fa],p [0x2026374004,0x156e8008068dc81,0x8106eea01020dfd4,0x14041bf28000a37f,0x50014411fa0f0082,0x1f4000f043e80c02,0x87d1300411fa001,0x3023f43a01047a80,0x3a08f50081c11fa],p [0xf83bd4000,0x50ffa800063d7c80,0x47bf900068f7f2,0x391efe400143de,0xc800387bf903008d,0xdf400004cfe8006e,0x1efc8000c80fa002,0x7740000157e80,0x68fc8000c80ba],p [0x3050adb4002,0xb0bf6800561eec80,0xac79fa0000135f4,0x30fbe800021ff,0xd000343fea000507,0xfb4001f077e8009a,0x1f750000c3eea000,0x87fd400c60ffa80,0x141fe5003043faa],p [0x1dff2060,0x414b68040829ed06,0x81053ca13020a7b4,0x514f680006927,0xd0004d25fa00078a,0xdf4060115be8003a,0x2bfd0000caafa000,0x956f4060d15be80,0xbefd000acc5fa],p [0x1b11f4000,0x707e80000c8fc80,0x5bbfa031d011b4,0x3a02f680c02297,0xd000b053fa00160a,0x774260114de8041c,0x29dd0000ccafa003,0x280774001332fe80,0x17fd001941dba],p [0x81817f4000,0xd02fe8000a39fd00,0x4c0bfa0009817e4,0x3e02fe8001405f,0xd000280bda0002a0,0x3f4000602fe8000a,0xefd0001419f9000,0x33f2000f1d3e80,0xc023a7d0009c75fa],p [0x102813f41a0,0x5027a800cc05fd05,0x1409da0040013f4,0x1402fe8002805d,0xd0001019f9002481,0x7f4003102be80000,0x317d0000c0afa000,0x817f4004c02fe80,0x9605fd0001503fa],p [0x302039f50e0,0x4073e804080edd06,0x8101dea000237bf4,0x2804076e800280ed,0xd100101dda001001,0x3b4002d027e8005a,0xefd000005bfa000,0x9219f400044efe40,0x62047d000480afa],p [0x167f4000,0x147e40024145d01,0x85008ba140b01374,0x2816024e8342804d,0x50a010b3ba14020a,0x37200030a2e80028,0x16dd000502d3a000,0xa167740014146e44,0x8080e7d000481cfa],p [0x9019f4060,0x6023e8003404fd00,0x68097a060081374,0x4157e8000811f,0xc8004828fa030a01,0x1f40016027e8002c,0x4bd0a00409ba000,0x2167f40004147e40,0x6147d0005003ba],p [0x16013f4002,0xc026e84c0204bd06,0x84c096a00090f9f4,0x63e023e800240a7,0xd0182808fa000205,0xff400040f7e44814,0x46d0182808da0a0,0x8133400040bf680,0x81eec819ec08ea],p [0x1206811d4060,0xd027a80c1a047500,0x11c3ea0d00813d4,0x33d3e800027ab,0xd00000a9fa000015,0x3e40666023e8012a,0x4fd0003409ea030,0x20e5f40062027a80,0xa8fd0184c08fa],p [0x300813f4060,0x1023e8980204ed00,0x9809da1d00813d4,0x1d027a800b804f,0xd00000b9fa270081,0x3f40027027e80024,0x4c7d0193008fa000,0x238bf4001225be80,0xc96047d0183408fa],p [0x18f1f4000,0x11e6e8000e3cfd00,0x14ffa000014bf2,0x8608ee4000e9df,0xc8014409fa037f81,0x1f40696023e80d7a,0x46d01ae008ea0f0,0x811f4000f023e84,0x802047d0004802fa],p [0x70c3f2000,0x3103e8000030fc90,0x8c1dda201183b94,0x400e187640006206,0xd0008047da001008,0xf9400200bf680040,0x30ec8021c78fa005,0x383bf400201e7e80,0x403ced00038a5f9],p [0x504772000,0x3b7e4023811fc80,0x24c1dfa000783974,0x601072e80c0e0e7,0xd0081c1d3a001f83,0xbf40063077e800e6,0xefd098041d3a000,0x707bf2000e08fe40,0x460efd0008c1dea],p [0x303045f2001,0xa08fe4003411bc83,0x423b90015047f2,0x4908fe4000611f,0xc8000c22f9000084,0x7f2000108ee4000e,0x11fc8007023f9001,0xc847f2001308fe40,0xde11fc801bc2379],p [0x20bf4001,0x3427e800342abd00,0x1871f900018a9f4,0x104153e800022ad,0xd0001c55fa00788a,0xbb4002a1c7e40000,0x38fc818280cba001,0x701b74002e034e80,0x141add00028353a],p [0x303005740c1,0xa00ce8184e01dd00,0x184fba030301df4,0x1a03de81802079,0xd000187ffa030307,0x1f40c010e4e8000c,0x4afd0184c0cfa000,0x2b3f40006166e84,0xc0c019d0000d08fa],p [0x1be1f4060,0x60d3e8000c01dd00,0x1580dfa0001869f4,0x6060d1e9580c1ab,0xd0000c347a000d20,0xaf400560d5e8001e,0x67d0181802fa000,0x309ff41e0600ae80,0x1e065d0181803ba],p [0x3687bd2001,0x70f7e4001419f480,0xc3df90001879f2,0x10f7e400021ed,0xc800703df9001c87,0xbf200ad0f5e40000,0x19fc800643de9000,0x67d2000064fe40,0x1c61efc80018a3ba],p [0x512bf4060,0xa36ba801100a7d00,0xb82f7a003685fd4,0xa17fe40006177,0xd002202efa000085,0xff400010bee80038,0x17fd00001d7fa000,0xb8bff2000017fe40,0xc141e7c800b83d79],p [0x30684cf4060,0x71f3e80006bf7d00,0x1f7fa0001bedf4,0x3173e80c142e3,0xd0000c5c7a000782,0x9f4060a00be80014,0x27fd0782802ba030,0x500574142700ee80,0xc141c7d05004393a],p [0x30698df4000,0x6c7e40c1a017d00,0x4c7fa030681df4,0x1a0103de80006947,0xd0000cc4fa00002d,0x3f200f7166e80006,0x737d0000cf8fa030,0x9804f4000139de80,0x27cbd0004c3b7a],p [0xf0081cf4060,0x103de80c02073d13,0x40f5a1d0081ef4,0x4e0103de80c0ebc7,0xd0000c7efa00008f,0xef400002ffe40006,0xa17d0000253fa030,0x870f4001c397e40,0x24abd00000e5f9],p [0x7875f4061,0xd00be8000283fd00,0x983bfa0000897f2,0x30ebe8000083f,0xd0000235fa000009,0x7f2004500be8003a,0x27fd0000485f9000,0x10bf2069603be80,0xc02077d000740ffa],p [0x1c09f4000,0x38f3e80006fc7d00,0xdf2fa0001bf5f4,0x3993e80006b97,0xd0000d72ea0001a6,0xdf400034dae80002,0x93fd01a5802ba030,0xaf5f406015c3e80,0xc4c017d0000c4cfa],p [0x1,0x2afd0000263fa000,0x49f400035d3e80,0x6a27d0000e78fa]]
def p11u2d4 := pageBank extraWords 9 876 43 #[p [0x104813d20,0x12a6027a4019812,0x4f4800982409e90,0xa0481392002809,0x26a403c81204e48,0x1413e9003a04,0x8139200120414f24,0x12409f4800015,0x413f900000487fd2,0x20804fa400004,0x409f4800008813c9],p [0x2e807720,0x132efe4000034,0x9fc800006813790,0x60082772000209,0x76e400004009ec8,0xf013e9000004,0x813d200001204be4,0x41204fc800682,0x409e9004904813d2,0x12bb023a400481,0x20474800182408e9],p [0x30bf20,0x20704de4000012,0xa1f480008254d790,0x104872f2000062,0x4fa400005809fc8,0xb013b9001300,0x826f200002e04fe4,0x5c09bc800500,0x413b900007d027f2,0xfa04de401740,0x209dc800000cbaf9],p [0x5d0080b720,0x6404fe40000c8,0x9bc801200413b90,0x902085d2001204,0x1dfa400d01204e48,0x824c3e9000004,0xadbd200005104fe4,0x12a2f4800780,0x412f9000007825f2,0x2095dbe4000c0,0x2097c800030803f9],p [0x24008df720,0xa3701784000002,0x9fc800082042f90,0x240082372000048,0x13e400044402fc8,0x2408804d9000111,0xbb200003411764,0x442617c801200,0x4c3b900009e809f2,0x2025b7e400041,0x2217c80008247779],p [0x101356f20,0x142128364005c04,0x50e8800005c05f10,0x34020efb200000f,0x1a3e4000c02347c8,0xd0c7d9000001,0xb0df200063402364,0x46804ec80000d,0xbd900011b885f2,0x99017e401000,0x202dc802026005b9],p [0x114885f20,0x1c2910bc4083852,0x2d8803280405b90,0x12a80af20000be,0x17e400ac2e02e88,0x13404f900010f,0x80bf2001a1f017a4,0x1343e0274800087,0xc05e900c60f80bd2,0x141f0172403043,0xe02d48000884a0f9],p [0x9091f20,0x624023e4009002,0x4dc800019849f90,0x1312013f2000031,0x13e400000a217c8,0x81405f9001302,0x80be200002402fe4,0x247f7c80009f,0xc09f9000d3f813d2,0x13ffe4003c7,0x4027c800038005f1],p [0x140080b720,0x2414012e4a05808,0x2dc940b01005391,0xa140200b52002816,0x16e400502c029c8,0x903804f9000407,0x85f204080e016e4,0x800802ec80000b,0x405f9001212009f2,0xc804017e401900,0x802bca40081005b9],p [0x204010eef23,0x408021dda400487c,0x27c800902804f90,0x40b80be2481404,0x136450040802cc8,0x205c05d1001203,0x9f2003404017e4,0x680802bc860081,0x5b900120a009f2,0x2c04017e400580,0x802bc940081005b9],p [0x60d02009d23,0x4080210ba4003408,0x21748d0081005e90,0x13d00af2000054,0x17c402540802fc8,0x681005e900041c,0x885f200c404017a4,0x15002fc801601,0x5f9002c0200b72,0x4c0204015e4684c0,0x802b4800208476f9],p [0x240102009f20,0x2401013e4180408,0x27c810200842f90,0x102085f2980204,0x176400980802ec9,0xd0081005e9001d02,0xbd200b804017e4,0xb802fc802380,0x409f9000023813f2,0x244c013e400489,0x6027c920681004e9],p [0x640380af20,0x48011dce40001dc,0x2fc800003c48b90,0x31200572000624,0x3be40000483ffc8,0x9059b9005102,0xbf20000046bfe4,0x4a07c800000,0x140f9000052809f2,0x52be478040,0x8027c800781004f9],p [0x26060080a721,0x802021dce4000104,0x2fc80018a804f10,0x15085f200022a,0x16e400b80c02dc8,0x170180539000a0d,0xb7200141a014e4,0x804602ec801008,0xc05c900200b80ba2,0x23c016e400014,0xe02fc80323b80579],p [0x62880b720,0xc01016e4006904,0x2bc800781804f91,0xe060080972001e06,0x12e4181802025c8,0x60080842b9000600,0x88572183401014e4,0x188e01dc800d01,0xc05790c010380a72,0x18021c014e400015,0x802fc80030b005b9],p [0x13e00af20,0x1a211d9e4003c14,0x27c8f0500404b90,0xa238077228021c,0x14e400b82e02b88,0x3685c05e100030b,0x809e200001710be4,0x2202e0278800b80,0x842f100000b885e2,0x217017c400042,0xe02d8800e05c05f1],p [0x791df20,0x3a07017e400008e,0x7fc8f0081c04790,0x60103808f2040e02,0x109e400040e213ca,0x60081c05593a0103,0x80af2008e0103de4,0x25807fc80008f,0xc057900013180bf2,0x340207015e403dc5,0x802dc80009cc0579],p [0x102043f20,0x917e4000456,0x10fc800015421f90,0x12d843f200025b,0x876400041210f48,0x4804f9000149,0x80bf20000016b7e4,0x8c027c800000,0x8cf9000f0e809f2,0x283017e400983,0xa02fc800020c05f9],p [0x16043720,0x2601085e4040002,0x10bc80000b821f90,0x17042f2001401,0x86e400003410fc8,0x682179000600,0x84372000084087e4,0x41c10dc800008,0x21f9000010043b2,0x133087e402ac0,0x210dc800004820f9],p [0xf00841f20,0xf083e4000c02,0x107c801300421f90,0x13043f2003a01,0x87a400003a10f48,0x269f9000103,0x843f2000207085e4,0x7e10f8800000,0x1e1f900010e042f2,0x737e400012,0x810fc80000b021f9],p [0x11033b20,0x255045e8000002,0x5fd000000019f90,0x1040f7f20002a9,0x85e40004b410dc8,0x5580411b9000024,0x41f2000222087e4,0x12044106c800088,0x821d900012d823f2,0x25b047640000b,0x622ec800014421f9],p [0x300889f40,0x2601115e8000090,0xe7d00008881dba0,0x113f400905a,0x113680004b422cd0,0x180444da001300,0x88ab400902207368,0x4440ecd000011,0x45da000000113b4,0x311136800040,0xa22ed000981445d2],p [0x1d03823d43,0xc0207041e8e8040e,0x8b500008fc11720,0x417fe2000001,0x756e8000000d2fc8,0x8203db9000004,0x67d200020808ee4,0x1030fc800008,0x89da00200408f94,0x40081876400009,0x5a7d000096845ba],p [0xc8dfd20,0x6e7e4000c80,0x15d000000071f90,0x19a1f2000001,0x346e4000c80985d0,0x10071b9000320,0x1a172000098346e4,0x13204f500020d,0xc3dc9000f0e821d4,0x4c1d047a800041,0x25f480000204be9],p [0xf87b920,0x6c10faa801343e,0xe7500003a43fea0,0x10287fd4001405,0xff2800003e0cf48,0x3c7af9000300,0x8f5f200001d1efe4,0xc1a3d7c800018,0x87bf90003050f5b2,0x3c1efe400000,0x6997d000000167f9],p [0x158bfb20,0x62b0f364000056,0x19ec80000ac33c90,0x1594bf2000601,0xfbe8000c1a1f750,0x7c3dd9000000,0x3a7f4009a010fba8,0xc021f75000026,0x83fea00036307dd4,0x9a0a0fb28000c1,0x41f65000007c2fca],p [0x332805740,0x607e8004cca,0x19d00000005ff90,0x19ddf2000001,0x3bee400002677fc8,0x16010539a001302,0x8a7a400002906764,0x12ffd00000a,0xc4bf9000300954f4,0x35f3e800000,0xd0fc80000ad69f9],p [0x644bf20,0x101067e400007c,0xcfc800002819f90,0x5033b2000006,0x67e400001c0cfc8,0x21419f900001a,0x33b2000009067a4,0x7442fc800000,0x231f9000001b21f2,0xcfa400007,0x40cec800030059ba],p [0x40833f20,0x103067e4004c0a,0xcf8800501419d90,0x40033f2000085,0x2fe40000920cfc8,0xc18f9000006,0x279f2000001067e4,0x980cfc800012,0xc19f9000006833f2,0x39067e400002,0x60cfc800004c19f1],p [0xa00817340,0x52276800000a,0x1eec80000c500fa0,0x102a037400001a,0x2fe800003405bd0,0x30040bba000002,0x8abe400000508fe4,0x620e7d000081,0x41dba000010017b4,0x31063e400000,0xa9e7c800081419f9],p [0xe817d40,0x4e0102fc800004e,0x5f900000c502fa0,0x102a06f40000aa,0x2fe800015405dd0,0x184c0af2000016,0x17f400002c02ee8,0x4c0205bd001884,0xc0af2001300816e4,0x50bfc800000,0xa1efc80188280ada],p [0x14028a3720,0x12063e4000408,0xcfc800681019e90,0x33033f2001404,0x67640000280cfc8,0x5019b9000028,0x817f4001e0102be8,0x1e057d001880,0x40afa000300815f4,0x4c0102f6800004,0xc05ed000e8040bea],p [0x1205015b40,0x4402768001408,0x17e900028103dd90,0xb017f4000016,0x2de800500205dd0,0x5bfa000002,0x967e4000005147e4,0x62145d000a05,0x80bba00140b01674,0x1a1402ea800002,0x82ddd000a014b3b2],p [0x70dbf20,0x10516be8000006,0x2d7d00000045bba0,0x68b7d4000020,0x16f6800005a23f50,0xb46df9000000,0xdbf20000124ebe4,0xc402047d000900,0x40afa00002e017f4,0x620d023a800012,0xa05fd001882808da],p [0xb166740,0x143cee4000c28,0x285c800005851b90,0xb0a272001e04,0x72e81804080e5d0,0x247fa001602,0x3a7400080e18764,0x24206d000188,0x8da0000020c3b2,0x1216be800000,0x836fc800021c5afa],p [0x6140b011753,0x82816020e8004828,0x161d030a058083ab,0xc140b012740c1a14,0x22a8005808599d0,0xa010f3b900120a,0xa1720c2804142e4,0x580828dc800b01,0x513900030a05974,0x9c140b0e8000c2,0x8161d002f0502d3a],p [0x302045f20,0x20408ee4000c2c,0x47d0027058087a0,0x9058f4000616,0x21e801782c04bd0,0x30a00408ba000002,0x1e7f2000012143e4,0xc08287c800081,0x51b900030a00574,0x3cfe400000,0x6287c800000451b9],p [0xc813d20,0xc140102268004808,0x176d00008102f9a0,0x20bfb2002404,0xf364000c081e6c8,0x8103d9900000c,0x8139200061a023e8,0x241a3d000186,0x8087a00560d012f4,0xc0c01022e800000,0x838fc800004822f9],p [0x183f20,0xae2a3c8000002,0x54b90000150c1f10,0x183e2000695,0x23e8000c1a04750,0x198808ea000001,0xaa1f40c2601021e8,0x4c3a04b5030684,0xc086a00000905df4,0x417fe400002,0x41e7c80018103cf9],p [0x260e813940,0x20412fa4000c3a,0x47500000104be90,0x32e011f4000003,0x2e3e8011402047d0,0xe89c09ea000102,0x10bf2000004217e4,0x125fd000001,0x1b1e9060d00811d4,0x6013d1e800000,0x654790000004a97a],p [0x43949f20,0x20297e4000040,0x52ec800003c78ba0,0x3008f174000003,0x53be8000006527c8,0x4a5b9000003,0x94bf2000702023a8,0xdf8046d034b00,0x408ba062600811b4,0x62602368003c3,0xa0475030e80408ea],p [0x23070c3920,0x407d077240000ae,0x206d000188046da0,0x571008d94000620,0x11b2800800a23e50,0x8c2fca000010,0xbfb200062018364,0x4630ec800008,0xc61c90000101f792,0x3c187e400807,0x823e500100f061d9],p [0x6f00846720,0x60a08ae400005c,0x11dc80000b823390,0x19d9f2000001,0x3b6e400002676fc8,0x38bff900000c,0x83bd200ae23073a8,0xfa0ef4800000,0xc60f90000001f7d3,0x5c40230732800805,0xa23e5001183861d9],p [0x300847720,0x60108ae4009c02,0x11dc800009c23b90,0x303845f2000207,0x8ce400007e11fc8,0x187022f900010e,0x467200004a08fe4,0xc26117c80000b,0x23b900130084672,0x66f08be400000,0x211dc80019bc2279],p [0xa2b06a740,0x61a08be40000ac,0x11fc800186822790,0x560d046f2001e06,0x8ae4181802115c8,0xd0042339000613,0x8477200005108ee4,0x6cd7c800003,0xc22f9000300845f2,0x2708fe4003c0,0x2115c800003c22b9],p [0xd0e2f20,0xf152e8000c02,0x2a5d00000aa15d90,0x820e1f200002a,0x6d3e40001e238ec8,0xc70f900001c,0x369f20000011c6e4,0xe38fc80000e,0x22dd900031701974,0x62e030e8000c1,0x41a5d0001828343a],p [0x4503005740,0xc01216e4001834,0x279d00018680e7a0,0x6060081c74000c01,0x1fce80000012efd0,0x18bff9060600,0x87074000c01254e8,0xc72fc800000,0xd58fa0000002c3f2,0xc2606008e800015,0x8019d000000d04fa],p [0x76867d20,0x364be4000000,0xe4f48000065c7e90,0x1b3df2000606,0xae800000c71fc8,0x3068e37900030d,0x208f400001a985e8,0x3471bc800001,0x885f900037c00574,0x1e060d0e818183,0x4011d002b018033a],p [0x2507bf20,0x527e4000d5a,0x1e3c800000c32f90,0x86772000019,0xe7a4000000b7fc8,0x18643ce9000056,0x866d20000030cfa4,0x61974800000,0x433e900000086752,0x1951fa400003,0x239f480000656fe9],p [0x336879d20,0x880f3e4000c14,0x197480000b833690,0xc85fd2000003,0x833e400001e1e7c8,0x18043cf9000013,0x87bf20000003a7e4,0x3c021e5c800180,0x43cb900270087b72,0x7400ee4000c3,0x81e7c80008703d39],p [0xf0085d740,0xc000ee8000438,0x179d00000024ffa0,0xbaf74000000,0x68fe40001102f7c8,0x5db2f9000001,0x8bdf200002f6cbe4,0x22ffc800000,0x45fb900000e0bff2,0x2f2876400000,0x91fc80018b83c79],p [0x3009ccf40,0x6013e1e8000026,0x25bc800000199f90,0x1b31f200000a,0x217e4011414015d0,0x500485b9060a00,0x87074001401254e8,0x126fd000002,0x8e5f90000170bef2,0x6d17fa400001,0xe177d000009c2ff2],p [0x6260081cb40,0x1e1d039e8187402,0x73d000081c4b790,0x450081cf4003a27,0x3de800040e42bc8,0x18047e7a000001,0x97df20000012fde4,0x10ffc800000,0x4e579060d0081cf4,0x35a3e400005,0x8efdd00000b20fb9],p [0x1cd9f40,0x6260ebe800001e,0x257c80018044af90,0x13097f2000001,0x57fe400000119fc8,0xc4af9000000,0x2bff20000450ebe8,0x4e83fd000009,0xc4bf900000e90bf2,0x190fe4000c3,0xa077d000001c4bf9],p [0x43bf2000000,0x84fe4000006cb7c8,0xd9cf9000001,0xb29f20007375caa8,0x69c7c8001a6,0xdecba00034da7172,0x6f900ae8000df,0xa015d0001a6c02ba]]
def p11u2d5 := pageBank extraWords 8 390 52 #[p [0x11810f9000,0x118c2f9000000,0x11812f90000004e0,0x12f900000003d84f,0x900000003cbab900,0x197402b900000,0x782408e900120082,0x408e900002e02409,0xe900001602409a90,0x120502408c9000a,0x82409890000098,0x1413e10000240881,0x2c900000088813c9],p [0x120b009b9000,0x81442f9001300,0x8140571000012004,0xbb90000098900bf,0x100000011852f900,0x4d0087c04e900004,0xd07c05e9004d0507,0xc04c900000f85c05,0xc1000000118a0f90,0xb884a0d10000,0x1fcf90000078,0xd008d90000001186,0xef900000026449b9],p [0x90680479004,0xe0b0100479000009,0x5804799c140b010,0x43900120a058043,0x9004e0a058043900,0x3940f900000,0x2941cf900000908,0x4d90000000b442,0xf90000008b405b90,0x919004790000,0x789008b90000090,0x9002b90003120040,0x8b900000017049b9],p [0x571008c04c9000,0x1185c05c1000000,0x540f9000023010,0x4f900000011808f,0x90000000054af900,0xf0e81004e900260,0xe81005c900000791,0xc08f90000000488e,0xf900000095005710,0x2a042f9000d,0x208476690000090,0x5c04f100120205c0,0x4d100010205c0591],p [0x9542179000,0xf0e81c0479000007,0x91c0e790000163bc,0x5b90000078288eb,0x90000003f82ef100,0x785c04f1000f0,0x85c04b100010e05,0xc053100000311804,0xb90000000188cb90,0xf0306804390000,0x78188eb90003008,0xa804b10000008a84,0x2b900002b88004d9],p [0x4fc88da000,0x11047ca000000,0x110d5d9001300814,0x455200000088819d,0x900000988819d100,0x419f900000,0x96c45d900000787,0x420e900001307421,0xe900000e81c21e90,0xf0081c2079001d,0x81c21690000008,0xfc2171000000005e,0x179000000005cd79],p [0x1167e9000,0x11b9c9000007,0x8204ae9000013020,0x4be90000038204be,0x9000f0e81c106a00,0x1038204b6900000,0x820bf7100000000,0x5a5b900000082033,0xa9000000080d5d90,0x11061d90000,0x408c61c90000000,0xd5f90000001208,0x8da000000088d5d9],p [0x1a683eea000,0x7d63e9000026,0x87c2eca000000490,0x3fca00000007c5fc,0x900002687c3cc900,0x187c3cc900000,0x7da7e900000026,0x80bea0000001103f,0xca00000287c3dc90,0x87c19e90000,0x507c19c90000000,0xd66f9000001804d,0xb9000001a60d0b9],p [0x3cc19f9000,0x4280419b9000009,0xa1419f1000009824,0x19e100000000c32e,0x90000000b165b900,0x165f900000,0x1804eeb900000980,0x4ef390000098a419,0xd100000000219f90,0xda0f90000,0x18ac32c90000000,0x651fc90000000011,0xfc9000000001a7f9],p [0x9c19f1000,0x26bf9000001,0x84c18f10000000b0,0x19f90000000b019b,0x9000009804197900,0x9804197100008,0x804197900000005,0xc19f100000500419,0x9900000006819f90,0x6819790000,0x300419b90000000,0xa819f10000008381,0x9b900000008019d9],p [0x1882818d9000,0x11019d9000000,0xa0019b9000042804,0xbb9000009a140bf,0x100000014419f900,0x47418f100000,0x780418f900000003,0xc18f900000180418,0xf90000008313cf90,0x1300419d90000,0x9819d900000e8,0x419e90000000741,0x9e900001380419f1],p [0x1433e9000,0xc488da000000,0x14d5d9000018814,0x3cd90000008143d9,0x900000001433c900,0x2b0680b7200000,0x81423b900000001,0x461d900001880418,0xf90000008153cf90,0xa0419790000,0x2a819f90000002,0xa819b900001884c1,0x8f10013008141971],p [0x5819f9000,0x58197900000a,0x419b9000000164,0x19f100000a05819b,0x900000a058193900,0x685019a900000,0xa16419b100000787,0x40aea0000130740b,0xca0000008144be90,0x144be90000,0xe89c0be20000188,0x5027a0003098040,0xa720031098040a72],p [0x286409c9000,0x270580a7a00002f,0x580b72000000000,0x6df900000081451b,0x9004e0a0580a3a00,0x5e0a0580b3200000,0x585b3a00000005,0x6db900000b01451,0xb900000b01451390,0x900418f90000,0x17019f90000002,0x5419f90000090281,0x8d900000205c19d1],p [0x21c6cf9000,0x3c5aba000001,0x8045aba0000000b4,0x61d90000004146cf,0x90000000b5a8f900,0x806dd900000,0x8c6de900000000,0xc6cf90000000d9a8,0xf90000000046db90,0x346de90000,0x4888da0000000,0x10d5d90000188103,0xcd90000090143cd9],p [0x180450b9001,0x40b011133900000b,0x10f33900030b010,0x50b9004e0b010503,0x9000009058503900,0x30b0105039005e0,0xb010513900000a05,0x91339000000058f3,0x3900000185850b90,0x2705850390000,0x1858503900002f0,0x5851390000018106,0xd90000000486cf9],p [0x98104b69000,0x485ef9000000,0x4832e9000001864,0x8e90000090105ed,0x90000008105f9900,0x24409c900030,0x8103c9900000906,0x408c900000186408,0xc900000086409890,0x116fc90000,0xd010e3790003008,0x1022b900000b0111,0x37900030081050b9],p [0x181196d9000,0x31307408ca000007,0x8104ae9000300810,0x4ae90000130104bc,0x90000018104ae900,0x2287408ea00001,0x38104be900000e81,0x85e900000000227,0xf900000000cc0f10,0x4c1790000,0x57004a8720000002,0xb8c0f1000000950c,0x171000000004c171],p [0x1804ecb9000,0xcfae9000010,0x8c6dc9005711838,0x60c900001688c61c,0x900001008c19c900,0x2b88c2eca00000,0x8c5fc900000188,0xc60d900002b88c60,0xc900000188c60c90,0x288c61c90000,0x1880fac900001e0,0x8c61c900000003ca,0x4b9000001804a4b9],p [0x2b0042339000,0xd09c2339000001,0x8059ab9000022804,0x22b900030081c223,0x90000008fc233900,0x300870223900000,0x928233900030980,0x4223900000180422,0xb90000079bc22390,0x33780422390000,0x3789c23390000018,0xb822b90000018b82,0x23900000003cecb9],p [0xbb433a9000,0xdc8e9000000,0x6a1779000001805,0x9eb9000003004e33,0x90000000021bf900,0x3004bf3900000,0x3004e53900000000,0xd60f900000000561,0x3900000003c70b90,0x180470b90000,0x4e4353a0000050,0x68e3390000078682,0x23900030d0042239],p [0xd48f9000,0x54939000001,0x80432b9000001864,0x38e9000000864392,0x900000012833e900,0x1ab4326900000,0x3c32e900000180,0x432e900000009c33,0xe900000780432a90,0x180432a90000,0x1380433a90000018,0x6546e90000008654,0x7290000003b033e9],p [0x5a3b9000,0x3c5ef9000007,0x8045eb90000003d4,0x3b90000008705f3,0x900000000523b900,0x18b8326900000,0x22032e900000000,0xe3ee900000000ce8,0xf90000228043cb90,0x3ce8b90000,0x19d002b90000000,0x9ce9b90003008703,0xc390000009283d39],p [0x18984af9000,0x3d5ef9000000,0x1144af900000020c,0x85f900000181c4af,0x900000781c4a7900,0x30081c4a7900002,0x28740e7a00001381,0xc4b7900000e81c85,0x79000001804be790,0x223f90000,0x5004e5390000000,0x5c85f10000000056,0x5b900000000221f9],p [0xe40e90,0x1bd938b90000,0x18059cb90000018,0x594b90000018053,0x8b900000000e10f9]]
def p11u2d6 := pageBank extraWords 7 61 43 #[p [0x1a3d920,0x547f24000c3e,0xb174800007e29c90,0x4d0f8bd92000005,0x58fa400003e6ae48,0x26819e91e0704,0x94d200002335724,0x9804440ca88f0e81,0xc20690000230a973,0x5c46170130400008,0xc057ccd0f85c04c1],p [0xf02895d20,0x4c0512f24009c0a,0x25f0801881432c90,0x10286712003405,0x38dc40001e8057cb,0x109804187100007a,0x31f2001e1d063a4,0x983a0ce4800e89,0xc19e1061300830e2,0xac1a065c4004de,0x60cb880004f91ec9],p [0x1248811920,0x29102624180432,0x444800003c6cb90,0x3008d972006219,0x232400480a19648,0xb0151371281602,0xa26620000161b4e6,0x70580a281cde0b01,0x45131004e0b030f2,0xbc16065c670502,0xc0c1cde0a0581931],p [0x2281c4a790,0x7bd572000045,0x3a2e4000c02a41c8,0x3008643829000125,0x6652008a010caa4,0x180432a3148000bb,0x33290057118bd92,0xc4c0412b2401140,0x825748057004c071]]
namespace Cp10u3d5
def R := chunk book p10u3d5 (fun _ => none) 0 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d5 i n := chunkSafe noNext ok
theorem c0 : R 0 8 (p [0x888051,0x111109110110a091,0x8909909810030810,0x1011028801028089,0x1120909190b981,0x11111110111102a4,0x1111124311321222,0x2222190a04865111,0x10091110110ca321,0x9646866468024240]) = true := by decide +kernel
theorem c8 : R 8 8 (p [0x42324,0x4c40588880800840,0x44024000888,0x80820e8100926,0x822426e224462844,0x4600644420804444,0x6e602e6604464400,0x268668460244400,0x666684644204044]) = true := by decide +kernel
theorem c16 : R 16 8 (p [0x11110,0x2a22222222222222,0x2202211233273221,0x4332432413101233,0x3401202020222002,0x220472071212013,0x272710330d44406,0xe64e6e02402e64ee]) = true := by decide +kernel
theorem c24 : R 24 5 (p [0xb80103a,0x3981380b10001111,0x11100110110108,0x8800008808008800,0x8008008849000040,0xd826e6e200448240]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (cs c0) (cs c8)) (A (cs c16) (cs c24)))
end Cp10u3d5
namespace Cp10u3d4
def R := chunk book p10u3d4 p10u3d5 29 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d4 i n := chunkSafe Cp10u3d5.safe ok
theorem c0 : R 0 8 (p [0x240,0x210e0d8044448c15,0x10a888880a00022,0x232215036227001,0x11111333052c2b05,0xb24f1222a444ccc1,0x4a98889898295315,0x721260a5455cb3d2,0xa63312608aa8888a,0x11c706c02226442,0xa06c424632808544,0xc804541b01101118,0x1999b9a1a16b012,0x257e0ea914ec059b,0x9a1a0cb05812c162,0x21a0cb3d812cf7bb,0x96f2de3bcb60cc11,0x8130479843832011,0x2240d664801a8880,0x823c0211a043871d,0x622465a808550890,0x6410ea1422022319,0x4042a48080002281,0x4000008149000881,0x4040081400949881,0x1000008000000288,0x1429204a0000015d,0x400094280812900,0x5252420494e9721]) = true := by decide +kernel
theorem c8 : R 8 8 (p [0xcccc3b8545,0xd81039987700e01c,0x12240a503854e953,0xa4448001d400c200,0x40a024032018881,0x4005800025028030,0x8692019024244444,0x4422894888888948,0x8c88894808889488,0xf510191111911111,0x29111102a0022522,0x5522506222552255,0x394400442440a800,0x7791999a1a14b405,0x6030cc00db9a1b20,0x2b643d6868680ad5,0xdcdc57aa3a22a08,0xc09000000c002024,0x4018140741801800,0x61061010002220a0,0x40580c1555554146,0xb99ccac355416b32,0xa82d6505bb406b0c,0x97accc460099ba18,0x1b19a011aa221a0,0x9808461321246a44]) = true := by decide +kernel
theorem c16 : R 16 8 (p [0x11,0x400a0000c08140,0x4058800004c0588,0x40111110000000,0x2881310250000008,0x620a0000202c003a,0x414761e82d07ab4,0xa00a5720007480b1,0x81002a0520,0x162000090004a4,0x340b1002a2200200,0x8f40000000022ac,0x454028002882884e,0x115021200144,0x4140828b3201111,0x11132a26540a3088,0x8889489d088f5291,0x101ea2253d447bcf,0x52f3d53cf508888b,0x16111430215111,0x362113331036010,0x1204406244222222,0x6852d14989091117,0x43131511216242c4,0xd84c485a4957252e,0x528596ad444444aa,0x8288815001292929,0x102a006225225156,0x225205400c442464]) = true := by decide +kernel
theorem c24 : R 24 8 (p [0x888803d102a22,0x2225222250222219,0x44444444444a440a,0x9c01c80000000244,0xc310900a00000741,0x80ad000020212014,0x2008482d8821206,0x4829012222626020,0x5888085ba4161490,0x5622414805941313,0x15ac4c4c504c461,0x998098059401264e,0x606c682160c10240,0x81b2008890008198,0x189110ca05444443,0x2140902991ae8150,0xca222201219432c6,0x6480740a8642a202,0x544328c865911111,0x112902adba815e8d,0x740645a888949488,0xc88949489408949,0x4b5ca2d4a845a954,0x9604c2222222252,0x195a01d02bd1ae86,0x41916a2225252054,0xa06444a4a40a9408,0x9494b70a055b752a,0x11682583b1251eb3,0x3344449230f5a12b,0x166e88686230258,0xc34343d6812cf79,0xb72d4b10f608c3d]) = true := by decide +kernel
theorem c32 : R 32 8 (p [0x4001200074810,0x101101e9000001,0xd02404a0002e4888,0x580911d1d1d50,0x5495fe631d004e3,0xa3aa33a04f40d842,0x36a2b868d8e3aa60,0xf5715e43d27b8a95,0xe4297abb90956662,0x2850cdc91410cc91,0x48d1109144c061a0,0x9808162111022222,0x1144a4444444a446,0x4444a404444a447a,0x880c888888c04888,0x888995111e832222,0x2252243222522202,0x22d4a445a8f5ec3d,0x4a084a559988b013,0x374302305668046a,0x88826430c1184c84,0x11a91011111102a2,0x540a16ea22050a0,0x48142a00f4432804,0x2d10ca205012886,0x50ca1940a02480a2,0x323222222221940a,0x8b4284200f440a15,0x1021110ca0544044,0x4e445a81404f29e4]) = true := by decide +kernel
theorem c40 : R 40 8 (p [0x666,0x68686862318c0581,0x1b734319860b18c1,0x61a1a1a31ab9a3b8,0xef540588c84ac142,0xb2131a308124c5cc,0xcc8c15a011a33241,0x940460ac84050880,0x88c0c888f502a22d,0x4447a140902ad1ae,0x81500fa22220123d,0x4328651eb3d1288f,0x51ea33d47a88c8c8,0x88451100fa205444,0x4444a440a8c88825,0x11129011110aa205,0x464444006444445a,0x889494f5ca654004,0x1288894948800889,0x494f7ca3d4a044a4,0xa7ae510912a83004,0xc1946666e683ac04,0x895f82aa45db0186,0x66e6812d9005b21a,0x2204b25802c961b8,0xef1de2bc77ba08c0,0x9823006206c7218e,0x7b005495fe528790,0xc01b8e8e53007a3a,0x88d843c646bd535,0x7868d431dc87a4f1,0xde53cf78eadee43c,0xc06c900a19001a11,0x82086c0020132420]) = true := by decide +kernel
theorem c48 : R 48 8 (p [0x199,0x9a1a1a02b01852cc,0x9db9a184c0560b0,0xc161a1a02b543737,0x2deae683304604c4,0x912880d0fbcb9ab,0x4342001043722407,0x1d043248b4212801,0xd6082888824b00,0x66092c1090000000,0x224258060850000,0x11160500001151,0x605021060a1858f5,0xc85341090a6c0a88,0x888894815edd40b9,0x469a032114444a4a,0x4486444a4a44a044,0xa47a890f512a8321,0x8987a0500000002,0x88131025000000a8,0x620000a0202003a1,0x5c952901d84a65c8,0x1253a49610b33311,0x42622266e4832504,0x4c68d91180fb1401,0x8848324c8618a00,0x93010368c0c8c488,0x888886502a190b0c,0x865111101eb01444,0x32815101114a2d44,0x8443286580818820,0xa404888989808162,0x20a4161490562241,0x5808922826124c04,0x80b1313141315866]) = true := by decide +kernel
theorem c56 : R 56 8 (p [0x66520,0x4c70ca0093041d02,0x6c68228804d24a0,0x912001030411413,0x562c21b070c998,0x111213890000900,0x159142022221c344,0xa88888651112901,0x11111110ca222522,0x2270102d423a89c0,0xdc446f402b44401b,0x81c251069215600e,0x1a1c24199bbb8321,0x8b884f0533777315,0xe6242610e102488a,0x1991196840946244,0x4624404e22a49c1,0xc8c650a818ea1524,0x42906e80ec088e64,0x4040ac865190cf23,0x20309086282120cd,0x10845c4404888409,0x49c844044004c404,0x44580ddc4500d068,0xcb8ab44071d02081,0x2500501899910008,0x2020a0a2013c1098]) = true := by decide +kernel
theorem c64 : R 64 8 (p [0x2206c73d8e7b1c,0xa50f21621fe00837,0x8e8e8067d1c21e00,0x8d87bcf46f0d1a05,0xedd84bdcb5ef73de,0x9297b9ef153bca79,0xf03726026400681,0xa104359911109017,0x80340332e2adc880,0x8b40812a00020490,0x1508400204043204,0x94c1010404c21ca,0x9312240031d280,0x200040c40040c41c,0x5ccd0c58c0b58b18,0x8480001d20212800,0x8884004251100,0xea000250200000,0x16202d1a911d1d1d,0x1d0a7b18c18020be,0x3a3a3a0cf64051b0,0xf7868d8ec1b5dcf7,0x96bdee13d4f796bd,0xeece4af796ad02c2,0x2266a08880580844,0x800584c40004404,0x44c440289a008911,0x111132a223d0a308,0x88889489d088f529,0x1101ea2253d47a9c,0xf52a3d7bcf548725]) = true := by decide +kernel
theorem c72 : R 72 8 (p [0x3200,0xc484b0ac10a012,0x40581400004,0x5464b0e850031160,0x5f21450248485361,0x9881b1d1c7604f15,0x813d1ddd1c7628f1,0x58a3d03468d4a352,0x8d42352f0de3bca7,0x8af29eee53ca528a,0xbe52a63df2182200,0x6e2246e70c49887e,0xa06c1b897810e435,0x91800006817008,0xf22861a9c000cc00,0xc80c108de0e1c1,0xc3e1271d6019c097,0xe08e3864350c2007,0x1d2042108dc0040c,0x1074081b0838b891,0x8b00988ea2220504,0x4444444a40444a44,0x44a404206ae0cec1,0x7187505c6005c6cd,0x82424642ee446ae0,0xac4988fea23c09cd]) = true := by decide +kernel
theorem c80 : R 80 8 (p [0xc22246e424c8,0x439752387c03cbea,0x22087440a8088888,0x8651112901111009,0x11131102a0122223,0x3130131c328024c,0xc1024081b2099008,0x8908008180388b89,0x802b161111111433,0x102c04b08091133,0x132c4c05e913131,0x3012ce2626524762,0x20899602c0488888,0x999829092a21db24,0xf121245488999829,0x5361511313052a6c,0x2ae424c14a8ae16c,0x7b04a996c4983a49,0x488888999829156c,0x9304b08a91133313,0x6151131315361572,0x1262a2ad8f4a9a20,0x49256cc000020000,0x4400044553c8e19,0x1c7238e46cd80f91,0x6b465a04c71ca009,0x3400361401026028,0x8048649029120010,0x1041112316013109]) = true := by decide +kernel
theorem c88 : R 88 8 (p [0x2232d622,0x602dcc40d904c891,0x8500490c9231010,0x3431331611111192,0x2666425840fc8899,0x9898096218244860,0xcad26232494c8d26,0x2642475a20499642,0xc040002b30800011,0x3f200c001204184,0x158e402828088c85,0x5001010514055160,0x2222220222205480,0x39e08cc20d80c701,0xbe803fbe91124113,0x321324b63bec8cd9,0xdfc0c76016cafd11,0x11112916a057b750,0x28322d4444440a94,0xc88894815281112,0x96a055a9508b4330,0x2224a3d444444024,0x3288888048888088,0x86590c831d9ce764,0x1a5cfe76a3ad00f2,0x41dd55555050b824,0x1dd61aaa0a172aa8,0x2d652df359584ec9]) = true := by decide +kernel
theorem c96 : R 96 8 (p [0x4,0x123121321324b3be,0x8cc238df1be06c4b,0x8110108e4c841110,0x1029102510120500,0x2c6260240cc04c84,0x2180130100a61a,0x449481003381010,0x1102800102989200,0x1088d592bb297645,0x9c8b38d02e134108,0x808d264204844004,0x884f40088a099083,0x20d262a0940848c,0x4459048048c84cc0,0x6ad0da5b086d9c85,0x8139a0d11ca59110,0x3b0a120103b03ba0,0x98080d662889301,0x4cd111126188980b,0x445244446206c604,0x6828020c0c40c40d,0xd04cccc858b2121,0x6833340d0e3ad0cd,0x13cf9b90129a24f2,0x37116432c88cc209,0x820a00cb444303f6]) = true := by decide +kernel
theorem c104 : R 104 8 (p [0x888889998a96,0x1152226662602585,0x60905024c4858892,0x95e424c454b02b43,0x1892541db156028,0x8865111111910012,0x381cb018e162d063,0xa1b322d688894888,0x8f50299ba9408815,0x1111102a53222225,0x52050a9408881502,0xa5320650430502e5,0x2a22222223d40b9,0x6ea5012222222054,0xa624444a40a94088,0x8815299ea0619081,0x2659e8140b00ccd1,0xdb5911010eb43322,0xbf804008727cdc44,0xa00238410d608882,0x30065a222224c301,0x2220822222626649,0x6cafda79b2bf818e,0xc37d8d1a22014444,0x244404420af6077c,0x2a18393018e807d8,0xb5a2222d44447a81,0x72dd4a0240288888,0x815280911129ea05,0x7a940888815e8d74,0xa640c32064980a3d]) = true := by decide +kernel
theorem c112 : R 112 8 (p [0x8,0x402444e6e034ea5c,0x25f5ead9facdee06,0x408481a43606a000,0x7144322101043107,0x632001074711008e,0x82cee0a6c8c64018,0x99991d8433130182,0x612c86506c23219,0x26424813c0188802,0xb41333331561a8c0,0x35f7b0d809e9d00,0x36191e8d04a01a94,0x6a210d43105c3590,0x80d20e23a340cb0d,0xee64235108280160,0x4f22222a044c0844,0x841280b191009282,0x330016004b00200a,0x2222c44001afbc6f,0x404b42061b003701,0x29068d4461b24690,0x108201a59c15111c,0x36206f74491a834a,0x10906a0d2042028]) = true := by decide +kernel
theorem c120 : R 120 8 (p [0x888888,0x888c407fc119848b,0x4c1e908d049f0972,0x242266420a80c408,0xc91d91db0c76397c,0x31dba97d008668e0,0x44ee684008662ee0,0xae01dc474b8af474,0x9248e6e6803dca61,0x1939138919cb09e4,0x8c6f8c7ea25c9889,0x99998010a091c057,0x8397d83e063c7581,0x2e44444455a02bb1,0x31111052622ac442,0x4291156262c6024d,0xc598581580930126,0x2c08815c0080881,0x4008018890088480,0x469c9c79207220e4,0x59c6f509a0884146,0x9321022242024420,0xa00440c4058c0834,0x98a82502121111d2]) = true := by decide +kernel
theorem c128 : R 128 8 (p [0x1,0x1111112901129110,0x8100cba09b43f686,0x3d15da18fe9a4448,0x4814101898009897,0xb54b6476c4bc6a33,0x61265f5199391808,0x9790f19e13d1985b,0x12625d102b901000,0x1028208128090110,0x8108ff909b240e42,0x6ca5d8d5c6135180,0x901390000fb89312,0x612c49a5b1273510,0x695902dd024d0080,0x6c0d044a8346a121,0x901b80004003492f,0x11070d001bdc58,0x34b06a003598ac36,0x2da7330d81a0894,0x11e8d1a8c3489219,0x821a497818b86,0x83d61a3786b21e60,0x2884142d93010222,0x220212c044815089,0xb2130104a040002,0x22002200a60222c2]) = true := by decide +kernel
theorem c136 : R 136 8 (p [0x2000622220,0x208012040df58bbb,0xcf618fd40dbeb08,0x742824444480a909,0x4c501daaf8518d13,0x7dd7829f10be11ec,0xdc11cccc090c09dc,0xa5a3ba08a7502752,0x2022233334036212,0x23342bf89e70affb,0x27c1df8346cafd99,0x9a12009000226c09,0x38147dc0e10dc023,0x804e894888888650,0x2adba94048888895,0x48642a5321944444,0xb4e52811102a054,0xa0440a140980a194,0x444a44444a444444,0xa4444a4442040032,0xe826d1c7a05f4576,0x8cec26a132221210,0x542442682ef033e0,0xe58d3bf1f60c7b7d]) = true := by decide +kernel
theorem c144 : R 144 8 (p [0x4c100c36380,0x10739f79a69c339a,0xb6af3433f0de1bc3,0x78e8d03c246f59ea,0x236cd9e1a06ce0de,0x1a3688d4b4468d2a,0x37288d1a352d11a3,0x408d6b4468d1a952,0x8d1ac46b1531ec68,0x1222224c4c051081,0x98996bb1df664ec,0x72e0efb1c322d68c,0xc4c4cc77d111111,0x990c930100002062,0x642c4c44104ccccc,0xc05980f311222323,0x1d321e76ce59df3a,0x670c4ba222222022,0x24004870916922d0,0xe5a0974387025f99,0x8111920000738931,0x46a5c31a1b057353,0xb886816e80c68888,0x881c7486810e1204,0x1c34000803b80088,0x3b80388ef7109e2c]) = true := by decide +kernel
theorem c152 : R 152 8 (p [0x370120,0x7032474d14624fa,0x87308623e6c02222,0x373010670c624c39,0xf521623e6c112137,0x110973a616c4b8c7,0x1be0dc4ba2422230,0x3322210409785270,0x25fa11c0c7806702,0x5c81118880808988,0x9beb7d625ec31f86,0xfb0876fa03499081,0x3010222020440022,0x260208884c840810,0x8128809180883791,0x6413472964444820,0x8130091c41190041,0x183580082208c004,0x4441182c00000000,0xc002000c0800c02e,0x240a24232e47fc8d,0x3906b235765ab84d]) = true := by decide +kernel
theorem c160 : R 160 8 (p [0x1113113113,0x1302232d76b46c5a,0xd923c57b6a9e45ac,0x9809111081188018,0x98b5b327619ed62e,0x1c9b1c722d684648,0x9880b1110100109a,0xd1b1df619ec31e2a,0x1b1c722d6c450359,0x8691d325e25c91a4,0xb12e8dc4bb0d442e,0x86212e76c6792308,0xe25c438972262882,0x862844e497d21c69,0xffe247c25f91bc09,0x7282486428260042,0xe497d22c6a33e0af,0xca4f8e1c0974e02c,0x4000444400444004,0x40440420d6417c84,0xd910722ce357184d]) = true := by decide +kernel
theorem c168 : R 168 4 (p [0x8,0x8898888880831223,0x12f6fac91dbe8d39,0xec8dcbea32222220,0x220007d0a96831,0xd3ea41b410e5f488,0x8998091008209beb,0x12f6fac72f86fb1c,0x32fa000000440240,0x88800080820e81,0x9262a4acac8342,0x33cad479236ca887]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (cs c0) (cs c8)) (A (cs c16) (A (cs c24) (cs c32)))) (A (A (cs c40) (A (cs c48) (cs c56))) (A (cs c64) (A (cs c72) (cs c80))))) (A (A (A (cs c88) (cs c96)) (A (cs c104) (A (cs c112) (cs c120)))) (A (A (cs c128) (A (cs c136) (cs c144))) (A (cs c152) (A (cs c160) (cs c168))))))
end Cp10u3d4
namespace Cp10u3d3
def R := chunk book p10u3d3 p10u3d4 172 10
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d3 i n := chunkSafe Cp10u3d4.safe ok
theorem c0 : R 0 8 (p [0x222220,0x24040d5226660a58,0x4b0db08c12c2020,0x4807c988b3052a02,0xe5b08c12a222ac40,0x2ec148dd2a6c2a02,0xe48a915622d15829,0x1ba58060b6118258,0x4afc03c98295361,0x531982cb812400e4,0x4444445480b73052,0x3a84b0db2295f91d,0x201f220205b98295,0x361511115202c4c1,0x4a9b0a8693052a6c,0x2a662364b052374a,0x90f96c93c4a80f96,0x7a3588d4a4c59999,0x9a2208b01832c048,0x961c095256ec0588,0xb334112b0658cc09,0x632cd0d04580c196,0xb025828d6862c86,0xcb05812c1796f29,0xe3bca60c91bac54a,0x95bc0923058a9534,0xf602c45999a1a1a0,0xcb0122587025495b,0xb01602c0798b0183,0x244b6d8291bb0254,0x95bb0502e59b9a08,0x95832c148dd812b4,0xadd82c34341960b0,0x2582f005b42de5bc,0x7596c19823026089,0x11012024444ccc14,0x84952c36c93c4849,0x12a5f64048a9113,0x33052a6c2a82aa6a,0x91562b2406ca80b9,0x62a46a9515c24540,0xb13560a54d855cd4,0x9829515c2d994afc,0xa996c4583a544888,0x901224244ccc149,0x2b52c36c31f2f324,0xa405097d90120172,0x226660a415b08293,0x522ac66296395017,0x2c248d52a6a56644,0xd61ac563254d4acd,0x84c52bb2ab24c14a,0x9b0a98cc45812547,0xb86f0de1bc348f11,0x6202635ef2962586,0x35297f993f2900fe,0x1bc37802c6b1e223,0x5ef2d1a9796d9e6a,0x35ad91a46cb56257,0x764b1fb28d636728,0xd42d46bd8a5ce35e,0x8d4a35eb52e71af6,0x29738d623528d62d,0x400c6bd8a61e358b,0x12cb1a9589718d62,0xd4aee891a2968a5a,0x384bbcf5d2c16a45,0xaa52bb0074ac52a9,0xc295ca922d48d1a3,0x470d12b36b45ad1a,0x256747cb1003a2d6,0x8b5aa56ed6aa92bb]) = true := by decide +kernel
theorem c8 : R 8 8 (p [0xca47,0x2bdcaf72e12ef3d7,0x7b772977bda2440d,0xdeb17aa70bd72a5e,0xa923972e5c394acf,0x2e5a3972959e5f39,0x72ed8a7caa4aecae,0xd495de5ab55554e6,0x9cb92ebaa0b742e6,0x539734067416ed66,0x15d5610b4e720d5,0x61ac216e8530fc83,0x9042d01a02313555,0x5555869c8530f5b8,0x7680cea9cb90b587,0x6aab0d390b594169,0xd05313af3905297,0x1b14b99999824adc,0x48102060e39cccc1,0x256e240c1313cc13,0x80700c1c722708e0,0x1839e54950304e9a,0xde39c8399982700d,0x50207320b92ebc72,0x74b8f1c9102fc738,0x5787700e0182626,0x2700e01c2a74095b,0x9d2226aa9cd39aaa,0xa0a62667329ce13b,0xfa73586aa82d662d,0x2dbac207097d813d,0x39ac2e42d615fd05,0x30fa035862e50204,0x812a5489b9c9220,0x48c1030408142564,0x952204adc8c10304,0xa812204898781230,0x40959c92bb4287c9,0x5fed425c646aa12e,0x3224649152454977,0x9152454c1235408c,0x8b122a48a922a609,0x183b62a98bb48a98,0x315cb18bb58a9aac,0x7c95d975a92b72db]) = true := by decide +kernel
theorem c16 : R 16 8 (p [0x1,0x140a0200040a4820,0x440a000040a004a4,0xc408804848564c36,0x488e458e493e4097,0x6e400e00000014,0x40a149350000000a,0xe820004a14040948,0x2929025e7a0d62,0x3e04d3cdaa23b5ea,0xd411d8827b50036a,0x45aa16a862918a5d,0xe862c14304aeccbc,0x12d0b142a48a9431,0x609172d5ac56b15a,0xc582d4acd8823b58,0xad6295fb5f2a4b6c,0xaedaa92bb2bb8a5b,0x65b6000002404892,0xb7000a0c22ac5801,0x4048904a01477086,0x11502c00a25d2c00,0x4850509043201258,0x5608501d03a14770,0x86092bf22ad14b0a,0xc100a26e801d8510,0x1090a203006f0596,0x66aaaaaab0d390a,0x6266704d61aaa0a6,0x70c3c4ddaaac34e4,0x2d655171d790b456,0x82dd5a6b626ec152,0x771ce41cccc13806,0xa810398e71c9d2e3,0xc7206ae3903060e6,0x1dc035700c1c8227,0xe01c2a740f13a4,0x44d5539a7355e6a8,0x29f5bdcca73e4efe,0x9cd021d55057b994,0x567587296dd15981,0x2b3835456794aee8,0x959d15985a03517,0x29d3a94ea53a9709,0xd825c607e84ccd4a,0x13a0767529d4a5c6,0x760a13a84e96dd13,0xa57e970d12b32e33,0x2f6345a95f9d4294,0xb8d097da5f284bdd,0x895da5f3e58a52e7]) = true := by decide +kernel
theorem c24 : R 24 8 (p [0x1448d14b452,0xd12ef4ad48b58296,0xe95d9b782fa56295,0x4a55245ac122e68d,0x1a345ad16b068959,0xd1a3b416e8b52bfa,0x3e5495dd12dba256,0xe5b6888948888881,0x8089489548940948,0x9548954e51001101,0x102a062006215e22,0x3e163e24fe30da50,0x3301f9b999998244,0x81aa040c1c739073,0x3048983840890304,0xc3f304e01c03071c,0xa5c03804b8f3c955,0x254adee91aa26ea2,0x2222555d44440c04,0xa4a4a440a8188894,0x948948150301101,0x31e3f129f111f1,0x22f0fbc482180b9c,0x7850a142ad0a6429,0xd2e302142ad0a642,0x890a64c990a25ead,0x5a756892256e8565,0x6e9e67f688e5c6ae,0x656e07e026706888,0xb511028222222205,0x4044a44444a44443,0x2888f5102a20501a,0x88800008560c3608,0x8e058e0ae6007600,0xae01fa5111111111,0xc81d64a444a04a4,0x4444328075112910,0xc82025041d42b3a9,0x4e7529d2a239d573,0x3a0a6017a4e9d4a7,0x529d4a750999a943,0x4ccccbcedd0573a,0x94ea53a0a684ea12,0xc73b7689d2b34a56,0x7458d16b04c3cbac,0xe959a54be4acd0a5,0x2e34269e57e85882,0x7a1e3c58965a530f]) = true := by decide +kernel
theorem c32 : R 32 8 (p [0x5dba61f74b9ee9,0x6d9b79b795dd5087,0xba10774b6ee83d83,0xb9ad83796d9879a7,0x97d9739738319739,0x5d95da2222194326,0x4b6d112902990874,0xab6ea0506432650,0x1fd12928cb940ab6,0xea503039a22d4a5b,0x852902a519720751,0x16a2d4a5b850299b,0xa8156dd40a64c3c0,0xeb114a4a40a95080,0xbf0260d1d00a222,0x2222d432948b5e84,0x1a05ca61e8b43901,0xfd10c994a4a40a94,0x1c888b50ca525205,0x4a044a4a40a94351,0x296e14a7be502bd3,0x134a33e40e8d620c,0x46a51ac510800000,0x60093a0f6025295,0xb8092823a0640000,0x30049daa025295b8,0x9822f4003030048,0x61011d0321818024,0x33808e83de53c548,0xe81820b4e96df29e,0x224740c105a74d6d,0x8cb11666686812c0,0x4883bc01535580c3,0x311325b6c6798b19,0x822b4b6db08c1822,0xa4d1db0cb960736e,0x6812d9005b208bd8,0x6812d9005b21a0ef,0x1de2ac7614f41181,0x304600a221943288,0x88948656837a057a,0x626864190cad35b4,0x328b5111292902a5,0x322d7a0d69465ca,0x2d5a5b694b70c2dd,0xa0ce86516994a4a4,0xa94145129296e14,0xab4c3d2a1168518,0x3b11532d55561aaa,0xc34e709758531333,0x826b0d55561a7214,0xce09aa0a62665ce6,0x5ac35e70975e5a2b,0x465cb9c8274adf6e,0x58888eee2b127683,0x1f1137b373893d1c,0x7608c40dee43057a,0x4c15e853c7608f47,0x15803c4600f658e3,0xb197908d43b4bdc6,0xc96a5770846bda3d,0x47682df21ea244af,0xf94a12e3edbd9649,0x7bf292357b2c92f7]) = true := by decide +kernel
theorem c40 : R 40 8 (p [0x30162,0x2cccd0d0d0658091,0x3df812a4add80b11,0x35580f316030448,0xc1123558291bb045,0x485fb0502e582edb,0x9a08b11832c1604b,0x58686832c1604b0,0x5e52d0b796f1d65b,0x6608c0982288865,0xca23d444a47b942,0xdd02b219f5a3d064,0x32f4d6d0ca059a22,0x252620547a0c9951,0x6a65ca15e9465ca6,0x55a5b69594ace329,0xd44ca9952b2959a6,0x5ca5769519532a52,0x52054a840a302622,0xa6500003a0014024,0xe8093a56e486084,0x81903a000140240e,0x8092021206400283,0x29218124240c804f,0x8501d04a74adec81,0x1d00a076b081d3a6,0x9e457b2c0912424a,0xc105a74b6fb682de,0xe1bc3786ade22c42,0xac6a5e52c429c6a1,0x2ff333e5237828f8,0x6f0d63c446a5e3a3,0x50f1d1bca6cf451a,0xb6ce5625776427fa,0x88d63668d98bc352,0xed2e31a946a11a96,0x29718dda3508d4b9,0x4acc6b162136350b,0x12f71ac7295d8d42,0xf46c56208e3528d6,0x2362a12e38888eee,0x8e3b1276a1ff1537,0xb3c3893c4608c40d,0xee893c960ef2183b,0xc4608f47658e3b02,0x78ac09e230d46c58,0x7bc946a5da5c6350,0xd12f784bc972971f,0x6de43db72847c217,0xbd14a95ff294a5cf,0xca4a95bf45425c64,0x48c922a48a9c246a,0xa92ef22a4884b916,0x2454e12305491524,0x76c5db848b953176,0x91625c65ee65f25c,0xb18bb58a9ab55495,0xd95da9525b65b794,0x8e57b95ee5c25de7,0xaef6ee57a5774488,0x49bd62f54e17ae72,0x9152472e5cb87295,0x9e5cb472e52b3cbe,0x72e5da11f972d5aa,0xa4aecaee8a92bbaa,0x448c922a48a922a4,0x895da98246a84591,0x624549152454c123,0x776c553176915306,0x2b963176b15256ec,0x7c95d975a92dbaaa,0x5495d95da92db2db]) = true := by decide +kernel
theorem c48 : R 48 8 (p [0x8880901222266,0x60a495a961b618f9,0x7992520240488899,0x9829536151212ad1,0x49ab058a58e5405c,0xb611aa54d4acc909,0x156260a54d85565a,0x93052a6a566d994a,0xfca9b2c458a25448,0x8889e92d2c33f2bf,0x22adcc4d59a92522,0x2624b4b0b06f3133,0x5222594b29616313,0x13352a258d4afcb3,0x29598d6ac7a9656c,0xa4d59aa166a07895,0x1c2b366a362b351b,0xb5a867b3566b1111,0xddc5608f472d893b,0x4b0f8e9bd9fbc498,0x81bdc5608f449e7b,0xb792c2de8e2b0d7,0xa2c72d833c760c8d,0x62d46b5843cf46bd,0xda5ce352e52e387b,0xcf62973f2d525b7c,0x954971f2d6a567cf,0x62973f6de4bdb5a8,0x679123148ed22a4a,0xec8d5525765eea4a,0xec8d50cb22c48a90,0xc722186a48a92c32,0x27bfb62a935b8a16,0xea62ed2fb225f6c4,0x29e2973b18bb50fd,0x8971a92bb52576a4,0xaed495dc44294606,0x80cb2e2accd10353,0x96b004092e2a0cd0,0x17708901661c7408,0x204b7112ee4e5ad1,0x1438eb4112e2ad11,0x5b88b4110a340020,0x8204131012e50061,0x24da012e00cc404,0x5b10944444445a86,0x5290cad0c740af4c,0x4d0c8422d4444a43,0x28150c865822888b,0x50ca5252054a0446,0x28f5292902a57225,0x2dc28b5696da055b,0x7516ad35b8224794,0xf1de53c558cb1166,0x6686812c048861c0,0x1535580c3319633c,0xc58cc095a5b6d846,0xc015355b0cb9822,0x759b9a04b6118300,0x4ed56c822c461a04,0xb64016c8683bc778,0xab1d893d04604c11,0x802cccccd1102580,0x912c3802a6ab0182,0x2c05999a32c11812,0xc24895bc014b5584,0xb3434096c802d904,0x5808d6812d9005b2,0x8b21e3bca78af29,0x82246088183044e9,0x6dc11030608952b7]) = true := by decide +kernel
theorem c56 : R 56 8 (p [0x4,0x4660262c328024c4,0xcc59e8cc0040c4c8,0x5919a4b219460812,0x81490c836001031,0x44040906c28020d8,0xd044980859226262,0xc600ac58c5889116,0x436c06d92c3250f3,0x3f1a378b3d06c400,0x1059eb2c915932d9,0x845ad6628592c704,0xca49942cd16608a2,0x40d46cc451a1146,0xc95966a36cb35081,0x366c9659596b659a,0x8d88b6608d92a234,0x188d2a364a6b3333,0x34440964314b0e00,0x99d9abb21822c059,0x99a2204b64016c82,0x2c058cb1986812d9,0x5b18a99b315a04,0xb6452bf80344bedb,0x228f6de6acd622b3,0x588a04afe0889ab0,0x440c188a0435c889,0x692d222c33fe2405,0xa189ab3524a459e4,0xb488b0b3a1899a91,0x126a4d4b1e973963,0x52bf67a4d5a292d2,0xc2cb2d49899a9516,0x6a559a812bf2a398,0x59af4566a5459ab3,0x5666928804c58650,0x4989999baa40036,0x140106260288c458,0x2048103634112463,0x2cc462c8409262a5,0x499ab411266bd5,0x104836140104c02,0xcb226862c600ac58,0xc58dc8811c586435,0xc433370d628c642,0x12871d21a841b3a2,0x4b711e4e600e3a40,0x843991000821bbba,0xa023d0e3a5c5411e,0x871774749823bc0b,0x788ec11d6666668e,0x812c564961c01da5,0xf6c5608b01666cac,0x663a04b64016c668,0x6812d9005b208b01,0x1ad025b200b63013,0x309469658d42cd62,0x48d5326ac1103062,0x4c92f7892078c119,0x355110ca1944444a,0x47b94b0d02b219f5,0xa3d06432f4d6d0ca,0x114444ca988051ec,0x32657a5b699532e5,0xd34a32e532ad2db,0x4aca567194ea2654,0xca949952a32a654c,0xa99532a658ca8146,0x1a8930f8ca060a65]) = true := by decide +kernel
theorem c64 : R 64 8 (p [0x4328b511111129,0xcad3ff40af4c4d0,0xc842194329950ca2,0xd5a5b694b70a2d7a,0x5ce9465cf2da2888,0x88b52916a572207b,0xa22d44a8850cf0d4,0x5a8b516a2de5a8b4,0xef153a5b7cb4a95,0xba2d466660263ff2,0x8024c4cc4590cb30,0x7fa2222021906125,0x4102b3041d06c2,0x82a0d8d044980b34,0x36141506266a00,0x40c4104504c42580,0x2b10962c41b10354,0x870d3ff2b2d786f0,0x7da2227207bc2658,0x1aa412880d4a565a,0x822566861aa40080,0x6d966084a040c946,0x8d084a3486b0738d,0x1ac4684091a343cc,0x86a11aca46f291b0,0x1de34928d07a3492,0x8d24a44444048091,0x3730523a84b0db22,0x95f91d2224204809,0x16e60a54d854454,0x8091313052a6c2a1,0xa85897b90164246a,0x9521f2c86497b950,0x1723498295361533,0xd1a59635295185b0,0xa623a3b208f47318,0xe5304603ae168dcb,0xa7b18f1812b70f6,0x585bcc616f476467,0x47472988a352c92b,0x78c1b0363948d2cb,0xe225794952b7e539,0x8788f29e53ca794f,0x2920a4a48888b18f,0x1202d0c4a59a9112,0x6eb20a594829631e,0x25815cf6585ac649,0x491161631313292a,0x258583439c989949,0x5162255948182547,0x30b11e53ca794b35,0x6531111d1d1c7608,0xa93dfe2ac4bde08f,0x1182301c7036396c,0x2de3b0278ac09822,0xb7a3a38ec09e2b02,0x788c0153546b18e4,0xa3528d43097948d4,0x3c7794f15e53c44a,0xc1e52a437f94952b,0x7e22a6a911111115,0x202d0c1484952c36,0xc93c484911131142,0xc8608b0523254b6d,0xb1ef123244c4480b,0x13052a6c2a68a404,0x693052a6c2a65a44,0xb6ca8ae163a44adc,0xa8ae1e5bca78ef29]) = true := by decide +kernel
theorem c72 : R 72 8 (p [0x2222,0x194445a088888888,0x8886411111116a22,0x542440a8824e048,0x80b260aee058e1d4,0x27c043d0b1eccd8,0x8e8e8ea802a4e6fa,0x398c091c7475405e,0x8e81236108da8ae1,0xbc3796a9bbd5dc87,0x8af21e52b70f11e2,0xa778af2162b261e6,0x79659659ec7ab12c,0xb62136c66f70de1b,0xc3786a5e52c447c6,0xa12ff333e5234897,0xf95df1111be1bc37,0x845c6a5e3a350f1d,0x1a227c46cf651b96,0xcd910fea2358d9a3,0x648e52dbe6a346bd,0xca352e52e31a946a,0x11a9729718ddb446,0xa5ca5c63588d4235,0x8e51031b2528d8ac,0x4aec6b14a5ce358b,0x110b1b15095fb331,0x142866e48a488648,0xa4668848a260304c,0x8619082a10114215,0xc075c167c165965b,0x43c165c04bc4d000,0x2281400000814900,0x881404008140094,0x98811000008994c9,0xbac8b3c841cba918,0x3c04991638000000,0x5102852409400000,0x2ba0800128501025,0x2000a4a4840929d2,0xe42d594c39e0ada9,0x67b5ead614d8881b,0x52c766632c44895d,0xb34440960244ffe0,0xa9aac06199a4c30,0x7fc095256ed9005b,0x8c1852c058cb198,0x5b0b604ad2db6024,0x6ac0153558099bac,0x4c87db4096c802d,0x9045a0ef075f1566,0xebe0e368030444dd,0x822060c014444432,0x86511291ee53ff40,0xac867d68f419110c,0xa1944412948052a2,0x2a222526540a9942,0x8b014ca8b5296e14,0xcb94afd02e530f4c,0xa66eb01329499502,0xa650680302600c01]) = true := by decide +kernel
theorem c80 : R 80 8 (p [0x250c003a004449,0x7030ef10c0147000,0x222004a024808250,0x4ac95092101a040,0xc0d51ccffcf2daa1,0xfb543f6bd6285bb5,0xfa444500851c1b00,0x889910a81b10918c,0xa0215132011506c0,0x44044600636760ff,0x6143654b63ef80b3,0x444432888881528c,0xb968a48651111102,0xa50222222054a33e,0x40e95222054a32e5,0x890ca19024a55474,0xd9ceabb9d2c78a93,0xe742bd6963c59acc,0xccb59a2204b218a8,0x7f004cecd5d90c11,0x602c286ccd110258,0x4c0161304580c5aa,0xcd1796bd683ad8b4,0xd6e0abd2e76c66ab,0x6cb4096c802d9115,0x90c1dedbc559af15,0x5b114095fc113b56,0x88183114a89fb33,0x3734342d60244e6e,0xea92e3602cdcd0d,0x6582c0960b110d0,0x659ec0967bddcb79,0x6f1de5b06608c098,0x22a44ed49e586d96,0x7b1eaa42ae206c72,0x58e4b1c8600a939b,0xe52944de3a3a04bf,0x94c01e81b097928d,0xe02352a9abc378ea,0x5ee4bdc9794f2562,0x8e67fe79658659ec,0x7ab10a76223ec4b4,0xf984dc1900891206,0xb32400d444041230,0x3670fb2cf133ea1,0x4623708d025e1c75,0x889196a021542241,0x9043a85088088c65,0x10a920238d9f84a,0xf83dc6967f75e117]) = true := by decide +kernel
theorem c88 : R 88 8 (p [0x66666,0x68e812c5649ffc01,0xda5f6c5608b01615,0x766632663a04b640,0x16c893959a1a04b6,0x4016c822c046b409,0x6c802d9044ec251a,0xc46a1662358b1582,0x2078c49126271240,0xf182206091111143,0x3012c60224809113,0x112c444c4c04b18,0xb899491d62886024,0x248a39913cb2259e,0xc7aa90c7222a647e,0xb333334440960244,0x54e00a9aac0608b0,0x1622ccd10456c096,0x1300584c11cacd0d,0x25b200b64116023,0x5a04b64016c862c8,0x78ef29e2bca794ad,0x82244bee0889bb04,0x48d5822060961012,0x222626260224b0b2,0x14963112c2282602,0x258c931313140979,0x413311473227fe44,0xffe4967961f52218,0x647ec444747471d8,0x22a4fff8ab12f782,0x3c4608c40d8e5b96,0x38ec095256fc5529,0x7bc09822f7a3a38e,0xc09e2b02788c011a,0x2571c946a51a8612,0xf291a878ef29e2bc,0xa78aade22560f293,0xa5b7ca4a95bf112a,0x56e0002430000088,0x84e0609e21802400,0x888184918202480,0x8090138409482128,0x13d0602a8e654f2c,0xa961b545f2a58714,0x1bcafd2222226660,0xa58560b649e24454,0x8899982953111313,0x52a62ae424c14a8,0xab967a54c6624c11,0x5549367927971517,0xe4869ed06b925972,0x66b333334440962b,0x24b0e00ed2fb62b0,0x4580b4966688812d,0x9005b208b0193558,0xc916868b025b200b,0x633592362b4096c9,0x3c600d12fb6c6026,0x612f6de42cd608f6,0xd9229f1240f18232,0x6ac11030624c914b]) = true := by decide +kernel
theorem c96 : R 96 8 (p [0x142850b8428,0x53264d6ccdd2db36,0xf0ae44810b742850,0xa64c99ba15c89021,0x429932e7099ba626,0x272e50a64c3f09df,0x85724429d8386895,0x225f666eb3334443,0xd684ac059ba21a18,0x8c096030d0d0f5a0,0x4b3d8e93cb52c258,0x84b0476a43a47a0d,0xed46f62607b418f6,0x969ed31b00022008,0x140001810280080,0xb100000980b10008,0x2121205922b924b,0x924791a1802fc183,0x8049800000002526,0x204a0000010c4140,0x405800074828e,0x94215a50052b96ae,0x4721f146d532dac9,0x5d105bdb0a74423c,0x30030332080111,0x6606600af8101220,0x2000248051c83004,0x809202484808609b,0x8103001473027fe0,0x4b3c0961961f50cb,0x8703f599999a220,0x4b01225870054d56,0x3045495db016632,0x65856da14c4096c2,0x30600a9aad9044eb,0x3198654b812a4add,0xb200b61183044e89,0x9b4096c802d91158,0xc1de2cbe2ac20fc,0xa58ac11225f70444,0xdd82246ac1103040,0x4861411dc0,0x15f00cc282000012,0x184041c0404a78a9,0x150ce0428e684ffc,0xb0cb3d0f5427fec4,0x20d0fd240215f06c,0x2222460a8085444,0x440500011011910a,0x81b1138018d9d8b3,0xd856dbab0ab8d07f]) = true := by decide +kernel
theorem c104 : R 104 8 (p [0x111111,0x10ca05084173440a,0x151021110ca05440,0x444e44328b404f29,0xe4a8169595d60d1,0xbd2981a531b7a106,0xc7ea22252222220b,0x980225225520540c,0x444aa44aa7288008,0x848894007403102f,0x125f11ef131f0cac,0x1fc0cd2cd0000008,0x62120140000004b0,0x15a0000404240280,0x4010905b104240c9,0x540b2a836551bcc6,0xcc0ce83da9fa74ec,0xc829012222626220,0x216e9058524158c9,0x1216f28262602b5,0x898989a188c33114,0xb2262e457ed60d1,0xbd4981910772262e,0x1800442de40,0x1814074183003080,0x81010002220a0405,0x80c004f9c0a2b815,0x6702bf654d0c1cc0,0xac4a61a221940a88,0x8804814c989a0543,0x288888048b502b19,0x922ce8150c854404,0xa8886590c831d40b,0x3a8367560e8a659d,0x7b35a0df17ea2222,0x22522d40a8156dd0,0x645a888888152819,0x1112902a5022252d,0x40a94b5cc22d0804,0xb0252a05a547ba29,0x9694d0de835bd16b,0xdb36aaaaa8299167,0xccac355416b32a82,0xd6505ac206b0a53b,0xc5c8f8a3d95fa65f,0x16df06702734f163]) = true := by decide +kernel
theorem c112 : R 112 8 (p [0x33,0x31142666e48a0666,0x48a4888848a26030,0xd04c040b10808a0f,0x9e115e125e062cd1,0xd68e0d1e025e2691,0x1112002c22282042,0xa22606c422666206,0xc020240884c4cca6,0xcdd6c2fec30ec687,0x66ec096400e4444,0x44d0a5890b121222,0x2e86262a2242c485,0x89b09a493492a6e4,0x3ca50c565397782b,0x8b2471507d899bc5,0x476a007111b616f,0x4751893d1624f6d8,0x2303070b6cc71d89,0x3d1c4613efb6c11e,0x631b78ebd2e78a3b,0x573f98c2de22c4ae,0xe1aad35bb2b07147,0xacf6db2d7b6c45ea,0x3db794b52bbeda74,0xd6fa2f6dedbca7b6,0xc517be5244bec888,0x29052a6264458405,0xa060d809096226a4,0x58878901622ac048,0x49572b6924249090,0x52c0ae480952fb69,0x30b580c9aa4242e1,0x21214925cb1898a9,0x63109623c92ec048,0xee61e17f23ac5498,0xa81177602cccb596,0xb3444345802c0629,0x7dc45642c2fecb59,0xba21a00b6445622d,0x15a2c3d68b1b596c,0x1db55b169add98a,0xd0d005b222b3583b,0xd17b6c588acd622c,0x4588a04afe228183,0x9999873048902845,0xec0c1c7382ef9982,0x448112060e392bf2,0xebcc2bf3b87ce15c,0x35bc2b3c34700e01,0x2bfcf25769dc3840,0x95f9daa88815102a,0x50b751009028541,0x734440a042de8865,0xca00944328650ca,0x50124051190184a,0x58941b128de2523,0xcc6cc0cc84398bfd]) = true := by decide +kernel
theorem c120 : R 120 8 (p [0x44445a8888f502a5,0x3d72048051111102,0xa501222253d40a94,0xf7c82222054a7ae5,0x900c906109a28164,0x51ee8a65d14c7ca1,0x5f9468cacd22223a,0x4441480b46d62b24,0xbdc84b0121245488,0x8829016262a42580,0x9092220a595a049d,0x62a8580909219320,0xbc4cd4495f90962a,0x58d97b6b1523548e,0x85c3c556f4523ac5,0x4a9a7b012b073330,0xee150273607330ee,0x1c038244814a070,0xa9d2a74889aafaf5,0x5e7d88dfacbde05c,0x2ac0fcadce0e206c,0x7218e7b00549cdf2,0x1819f8e8e53007a3,0xa088d843c646bd53,0x546c0d431d27ba4f,0x1de7bca78eade43c,0xc521dcfd95d60d1b,0xd898db131b6214ec,0x4b4c000ea0060cf8,0x20500201900c44,0xa202c0001281401,0x85048064891063d1,0x88f9c915c925c86,0x6c907c8d1c28c0ec,0x348211011a404749,0x88009109e801410,0x11d6041a48140865,0xc1188b018f9d915d,0x9bdd907d8d1ec84f,0xb0c994d88e8e8ea8,0x2a4e6fa14f40c7c,0x7475467409e81b08,0x46d450d81b1c754c,0x1eae2b27ba4f7214,0xbd5c878ab13e7627,0x4f756756762b46c4,0xd1d884db19acccd1,0x10f5a10b0166e886,0x2b0d00580c343d68,0x6802c9790b2d8e93,0xf618ead84304769,0x69969b5fed30b626,0x7b4c6f6a1fed2d3]) = true := by decide +kernel
theorem c128 : R 128 8 (p [0x888,0x888b080b40d7b012,0x12c56497b909220a,0x148291605e240588,0xab012121530d8a89,0x220a58585523da49,0x3019354b18a89219,0xb2c6262a58cd484b,0x11e18b62a46a91dc,0xc3c30e477b691d62,0xa54d3d8a81828888,0x8886502c32194444,0x407ac05110ca0544,0x44528b512110ca1,0x96020620ea059d3b,0x33a8dec4c0d698da,0xd0c753f482901222,0x2626220a41614905,0x6324058089228262,0x2c0480b13131343,0x158662290e4533c8,0xa0dc95cf31730322,0x18647e9111114330,0x12c222267ac05880,0x9131313012ce2626,0x2476218081602c0,0x48fd23f489b59699,0x81a931b2258657e9,0x6101222262622039,0x4b2149630102c04,0x8090d5941301202c,0x4c4c4c50449a1988,0x98b91317226969f6,0x616a4c0c898d913d,0xf4444440a8888043,0x568152916a2050ac,0x815102a205012888,0x8814090ca0203093,0xe71298625cac4a61,0x9d3431268e176e96,0x888f502a22d44024,0xab4c4d02a0d3a22,0x220123d4328f502b,0x3d1288f511eb3d47,0xa88c80d4521cecd0,0x6e898dd15cfa2607,0x942de2fd444444aa,0x82888834e0094949,0x488940188948050a,0xb112910a80622120,0x61f3e247e40de24,0x7e1a18598218938f]) = true := by decide +kernel
theorem c136 : R 136 8 (p [0x1111112a,0xb0a2220dd8225252,0x5222512520542028,0x94888b4301109003,0xf8f1e5f0d0f0fbc,0x29a19f79f7e1c7a2,0x22522223d40a9415,0xc822054444440a94,0xc8888954815282e1,0x4440a8152990203,0xb04f9127c6250dc,0x4a21994c7ca93e64,0x6de2cd4447a81511,0x100902a054444446,0x245a8f51ea054444,0x67a25119ea0325a2,0xd2660680f44b4e8a,0x3be5303ca586d4b4,0xd11111111ea054a7,0xae40911111102a53,0x1222252054a04444,0xa94cf502049904a,0x4244b9a2906450de,0x8ad5e54c7ca93f94,0x6cc0e94445a88888,0x8948888894888089,0x48865111ea200d42,0xa44403e304d306f3,0xea9d5168d1a1f4c,0xd28e0422442204e6,0x25cc05396b37272,0xd0e1a7c6350deca9,0x98dea3568c6b438d,0x9a37aa22223d4328,0xf50211102a19445a,0x89d08151ea3d4440,0x447a8b51ea73d4a1,0xc968a41981a03d14,0x77ca60794c0f2f56,0x25a6cccc4508899b,0x920c931130d5b223,0xd3c140108848324,0xc8618a00930119f4,0x6046268487841b81,0x8381af31730380cb]) = true := by decide +kernel
theorem c144 : R 144 8 (p [0x88829052,0x22c2c6ab1ec3473d,0x899091d21cb20a44,0x848a96313133523a,0x40429879352c0ae4,0xb1a95fb221965632,0x58d4afda2d962258,0xc84a8812bf613647,0x1cb319081e254730,0xb35266a4c590812b,0xf66a8800436cf40d,0xe1c34b2045662cf0,0x59a20944ac81240a,0x966ca72318b3b4ac,0xb520cb20166c9511,0xa196cb01e23b6580,0x8d2c66b3c36cf59b,0x2346f6db3db73333,0x3048902546fc0c1c,0x739c733048903806,0xe39e25d78e60e09,0xc2bf0398567c5295,0xfe01ce38e5ca1da0,0x609d35be22c6078c,0x9aa88815102a050b,0x7510110285432888,0x15902a20dda19401,0x288651ea1940a024,0x90a2320309483128,0xe251dc498198198,0x199ea5a7f5111111,0xca050443288642a,0x2422221940a88088,0x90886502c1165210,0x7520cea1b9d4777a,0x606b4c0d6f563f50,0x2a194444440440a8,0x150ca19822865110,0xc854433088888088,0x908b420ea419d303,0x3a80e951dd6981ad,0xea5a7f5999a221a0,0x4b0566888660ab61,0xa1a1a04b058e8e82,0x3cb48dd888130454,0xa41a9407da8ee606,0x606a7ac9fb24c0d1,0x11ea054432880881,0x56989a0541bb4444,0x46447a81588a3d45,0xab51168254446406,0xa290660680f44c0e,0x8a3be5303cbd5afd]) = true := by decide +kernel
theorem c152 : R 152 8 (p [0x2,0x21051a4047488908,0x910828003130106,0x41a48140879c108,0x801eb1f1b269b221,0xb20fb1a1d9eac3c6,0x53623a3aa0ca939b,0xe8e853d03bf1d915,0xd1d007a06d4570d1,0xb1c350f293b0796f,0x494bd5c464f7749e,0x93c4589f1f55cb1c,0x744363d58ad1b1ea,0xc66f70320424040d,0x81a080896e9a6387,0xa476cd1cb2c23a19,0x1000021838e83271,0x6471122e8e231c36,0x68d5cbb259e37a8d,0x1d71a68e34b2c6cd,0xee1bc35ef2d1bc37,0x988d03ca46a9e223,0xb7c358f2d1bc3786,0x81e3a3475f88d9cb,0xd946d9b3c340d9c1,0xbb6cc51ac46e51b9,0x46b11a85e9898dc6,0x3c46a5a2346b5a23,0x588dda352a51bb46,0xb11aa40c11ac5097,0x1b33344425603085,0x99ba204b01862b0d,0xd02592c21686e52,0x9792b1d8e9308608,0xc218da5a65a6d7fb,0x4c2d8981ed2d3da6,0x37b4b0d99a2b196a,0x2c2606c456031158,0xab0e9b1963036130,0x361a22b0188ac558,0x4c534f6a2651de32,0xb458dac6608ad2bb,0x66b14c2ec8e7b518,0xa2d1622b52d36422,0x4c3e2cc45b3b622b,0x3588b11622c49893,0x146fe22912fb2220,0xa4140dd2c2c22661,0xd360258c44040a9f,0x9611526202c04b00,0xc162258580609010,0xb7482935622c6580,0x99ba5804afcb0290,0xe596311202c04b31,0xcb0e1b0123ac58c0,0x484b012602078b01]) = true := by decide +kernel
theorem c160 : R 160 8 (p [0x4444444a47a81,0x502bdba0c8451111,0x102a543222252054,0xa044440a8f61ea02,0x5842190844d14835,0x286f456af29a1e50,0xd3ca687266911109,0x20a414899a2b0122,0x5f658c04b0809101,0x20a44c4c04b18096,0x1052ca44cd825809,0x56025843c6416329,0x160244becb02b96,0xb2c84b18091d8026,0x580c45602078b010,0x3040012860000110,0x6060000111001d12,0x484129210c03a024,0x80806a50204a4cd4,0xb4cb4d01da969b53,0xb6a60714c6da961,0x8000000011212c0a,0xc720000004458140,0x4545814084182,0x8616056341601903,0xe604b7c0c6581eb,0xb4cde2963810d7aa,0xaaaa5a64e6cad555,0x505a2b55414ce250,0xab4a9d2a7789f1f1,0x7a358f443313817e,0xaae65c6707103639,0xc72d832a4e6f90c,0xf9c740f7f29833d,0x1d1c846f191af549,0x6d8d8e1a97a4f711,0xe4bcb794f257bc87,0x989af9afa038e7bd,0xfb131b62606c7ab1,0x2d30003a88143e60,0x25000011028,0x8900012a05205141,0x203d22441df44023,0xe327ab21cb2ea483,0xe5d7aab986900000,0x124c3de401804,0x5408080000902012,0x40002480828a02a8,0xb00a9f1951eb2bd5,0xa2195ebd55ccee9]) = true := by decide +kernel
theorem c168 : R 168 8 (p [0x333344,0x4344960acd110d0d,0x45828d92d0d2582,0x998e8683ac862224,0xc19da876616617b5,0x1dd8a37ed2cf8a5a,0x714c2c8888aa2101,0x1110fda311016221,0x126260208414880,0xb0d62260204947cd,0x10898898b4d901d8,0x74d8b4cc5cc6d8b0,0xc888882905686221,0xfb2686267a584148,0x2b13131329e5ac64,0x8a96056e6e669290,0x724c0cc0d1de4981,0xb130393d50fd0000,0xc0000221fb2000ac,0xc2020404002b1c,0x80111050a0120418,0x1545c404004f8c0a,0x9f81ea0534d0a63f,0x549fc9a5088c4451,0xca5082b443152803,0x90510488c5103de,0x8910d055a38b4f87,0xdf901c6985f18bf1,0x619111161611370f,0xbb15212c048e9112,0x12c20a149890b212,0x1247429616113131,0x5212c04b090a11eb,0x2c6a24859081e258,0x878b0d64247509a7,0x9605642495809256,0x2560b21425c6444,0x444d0c04b0889e90,0x5686222626260259,0xc4c45815b98af112,0xb0580b1593f64fd8,0xa6d724c0cc5cc6e4,0x961a1fa888f502a2,0x22012055a6268150,0xa22223123d5b751,0xea3d40acf44a23d4,0x467a8f5119ea0325,0xa2d264501e8981d1,0x477caf6794b0cafd]) = true := by decide +kernel
theorem c176 : R 176 8 (p [0x44,0x42d85bd1d1d1b780,0xc49e530460b3e16d,0x98e8e8e03027b6c1,0x1e631b79ec6de630,0xb780bdbb19b60d98,0xeb3c56ce6d83db62,0x2f1da3dcd68f29ed,0xbc74ef6de53ca40c,0x1eda060a22220540,0xa88c88142a222320,0x544446447a8650ca,0x56228151009904a,0x1d8930b328ee64c2,0xf2a37992cffbf511,0x111116a058444432,0x6512116a223d40a8,0x908880c8b50281d6,0x2b08950ed2985e54,0x777a8def4c2de967,0x91fa8150ca222224,0x223d40a8650cc114,0xa88864ca2198441,0xff444844408843a8,0x7674c2ce985985a3,0xbad5cf5a59f27ed5,0x5555053273795555,0x4168ad5505a43415,0x6e1d42b78a19f14b,0x330f4433137eb2cf,0x4473833834447a88,0xf5116a197a736351,0x11107fd1ea19441a,0x8815ea3d41b2511e,0xa00d428b51e81d1a,0x848c11a9450ecc2c,0xc2f2bdfe546fca61,0x794b3fe969a22222,0x225220ff82225205,0x424a444a444a2440,0xa840511000292621,0x9e24be353854430a,0xcbe59e88e974a222,0x252197a7368888f4,0x11112929111028d4,0x4a7b852911ea197a,0x8354a23da728b468,0x140a865ea00d1a94,0x50ecb5d2cf2a21e5,0x2cfcaacf94b3e6cd]) = true := by decide +kernel
theorem c184 : R 184 8 (p [0x14,0x1400004cc5642402,0x8090a00002021201,0x40e850500922a064,0x80928052821206,0x4928192a70654b7d,0xaac7956230db3fb1,0xa844cc358ac6c10b,0xa7330d81a488491e,0x8d643243508d4226,0x1ac879b8692561bc,0xc846b011bd67efd4,0x17b239f6560ec903,0xd92c3440a0001242,0xe000002400900129,0x12825000924440,0x224240a220f2400,0xa04866459e45ae43,0x96492e440659e88e,0x1a4888a8d442a422,0x2242228242a66460,0xa04c3518281109b0,0x1094444643b62d76,0x44366f762d7b258e,0xc5ae53510186b158,0xde820f40021b0359,0x2480dc040a8346a0,0xd120cd03624f0d0,0xc81a59c14cdc346f,0x5952f9a5bf6471ec,0x905d9567b2596444,0x1482911130d20760,0x263f5484b2123a44,0x641488890b13012,0x12cd48e9352c0a57,0xe5814c3c9ab16b96,0x560316a9605c2459,0x8d4498a8166a04af,0xc92b51b2c040b212,0xa3856766295166a4,0xc59a812bf6420609,0x11111333212c2222,0x66626025841482b1,0x311090a350931216,0x864249590b018a5a,0x65a682f14c2e2969,0xed31b8a586d4b4d1,0x2168340d0ec0e8e6,0xe40ec64328d12791,0x9018483416011447,0x219f167f1678e1b7,0x9f167f24bf167c4d]) = true := by decide +kernel
theorem c192 : R 192 8 (p [0x444440a8,0x151009110ca05444,0x4644328151111890,0xca0544e5ab418ea5,0x3b37a61680e80ef7,0xebd41b7a79657e91,0x10120a06e9133301,0x2221b2622cc40588,0x9611520ac65a4b11,0x20a581485c9898b1,0xa1884b016226d644,0xd2c89858e9a3b8c1,0xa37912cf03f49088,0x808886d088808e92,0x1115240a84c840cc,0xc44c040b08089beb,0x20bb181b7db2b06c,0x5860180000004443,0x64001940194e4008,0x82a8008082804810,0x61010a21a4145800,0x50cc0a598153f025,0x9ed525cb3d11f26a,0x220540a8888c4814,0x2989a0544444460a,0x88156dd40a86502b,0x5928851102b0540,0xa880495984fd1282,0xe24c2cca3bed4cb3,0x28bed7ea22222252,0x1940a814cdd06444,0x44440a95065124a2,0x251940a9465cc222,0x2054520d006200c1,0x93a87674b5d6ad5b,0x14cb5a8beb517e2c,0xd22242414899988e,0x9012b54829133313,0x212242415a490564,0x2746931312568643,0x85990c5faac682f,0x14c2e2a3bed5cf8a,0x87ed7e9111114349,0x60a5455cb1192222,0x6260254c5488a198,0x951572c4dc55829,0x1d6285a4b5b09699,0x9287724b5f6a21c9,0x4cbda58f24b5cacd]) = true := by decide +kernel
theorem c200 : R 200 8 (p [0x11102a20544328,0xb5eb5987220540a8,0x86502bd2db441a88,0x142a194044328095,0x10ca3d04a3488c06,0xd13d341730bca80f,0x9595f29d9e53cb2d,0x32d344442a888948,0x8888651111111129,0x1102a02222054422,0x7020203d342d744d,0x3445742df4577432,0x329a8888948b5eb5,0x9a2223d0e4432815,0x2911106a253dc294,0x88650cad40447b4e,0x5168d2a3710c9940,0x40923689e996fa59,0xe55cbca797953df2,0x9e5cd9a000000141,0x84c4464000000242,0x8808000282880b00,0x2b1c8510d2c0a046,0x43080c954632a5ae,0x550ddaa3d959a796,0xaee266a220540a88,0x880481502a222223,0x22057a6268150ca0,0x5444460a25100818,0x49e99930b33f4ca0,0x3a0da0d993cb43f5,0x1111111111087d12,0x911ea22222544020,0x4403d342d745cb44,0x3743cb44f743cb1b,0x34000003a08482d0,0xe52042402a5,0xba09400080928050,0xe5ab7b88483d6a7,0xa66966174630e8af,0xdd13ff5262e94d2d,0x1111112916a23d08,0x44444329489ca511,0x102a5220220545a8,0x15038ef15e13d9d4,0x4f4cb7d2cf2c49e5,0x5fbca79794f2d4cd]) = true := by decide +kernel
theorem c208 : R 208 8 (p [0x900,0x26233200012002,0x48a8105097200014,0x4c01682808084814,0x14117954c32ae565,0x4b7d0a0f954570e3,0x74b12986cccd0d0d,0x1580c311622f6e6,0x861318c16182c343,0x4635437371dea8e8,0x130463214cd525bf,0x34b3d8f55268ea42,0xfd486f8000000090,0xc860000202748eb0,0x1201200404308080,0x9086701010101310,0x57e953b32a6165a6,0x60657ea93b32a586,0x81502a2222201205,0x5b7502a1940ac148,0xdd40a8142a205446,0x40a8151102822202,0x3093d33280e6505,0xcca03ad41b327965,0x7ea222222521940a,0x814cdd06444444a4,0x329508650ca22519,0x40a9465c82222054,0x5a0810026009d3d3,0x5a5aeb50ddea3dad,0x3cb5a797266a0540,0xa881511100902a05,0x4328158291ba8151,0x2a05328815902a2,0x2202220203093d33,0x28366505cca03ad4,0x1b32797f7ea25222,0x2221940a9465c812,0x22222552194a32e5,0x90ca2222054a32e4,0x11102a054a040201,0x2c04e9e9ad2d75a8,0x6ef51ed6abbad22b,0x2b36aaaaa82ad6b3,0xc135554568ad5505,0xaca0af728a9d2bf3,0xd32df4b330f7a330,0xf79f3cb4f32b7383]) = true := by decide +kernel
theorem c216 : R 216 8 (p [0x44444444a,0x4424b004a444a432,0x8558894894884886,0x50811080e802dc6c,0x3c6a70ad4e17a85d,0x21ee94e774a70371,0x1ee824744401b81c,0x25110b8ab0070d0e,0x120cd1ddc191c427,0x8299bbb98af0d463,0x9a5ae37a8d2431ac,0x4e343cd111111110,0x2a50111fa2252252,0x1940a14116a22220,0x54a044440a94088b,0x6b0a5070094a128c,0x62526c496b89ea95,0x89c4cd0ef2c70000,0xc0c00280003b818,0x1850400243000808,0x38ea92b70c202077,0x8080b90fd42696d4,0xc2d0fd42606c0722,0x684b0d2214834407,0x6047732202056432,0x8c86521901848441,0x902288e323e2cfe,0x2df4d34d3e457e45,0x7e0eb89acc91dccc,0xc890c89dc4768d5d,0xca5a39396a000d46,0x31a5bf64b5c6cd1b,0xd4691b8d3471a597,0xb614c474747429e,0x304794c11845785,0xa372c29ecb0b79ec,0x29e02f6ec095256f,0xd1d1d1c063394c45,0x1b1c378a8dc53079,0x48d237e3a47b94a9,0xe53ca78e9de53ca7,0x94952b7e52060b33,0x34343401602c466d,0xcd0658cc3301330d,0xd0d005b08c1e52d,0x1d0478ec4401822a,0x4c5d49a5fd30b626,0x6a4c5d49ef91317]) = true := by decide +kernel
theorem c224 : R 224 8 (p [0x88888,0x1502a2312220540a,0x8888c85111101296,0x23d4328651e96054,0x40266a27a682e617,0x94c0f2aafe5657ca,0x7fe87ea222222194,0xb0c888886502a24,0x1144447a81510111,0x16b1d4328f58ead,0x88a27a6a4c2f2a1b,0xe53b3ca76794f2c8,0xfd40a86511111019,0x2a0547a8150ca19,0x8329511111211092,0xd11239120ca19081,0x274d2ce9a5ad30b4,0x74075a836b4ffc8,0xfd42222202202481,0x48895d1111108898,0x8980816113110125,0x2060226fac4a6cac,0x6c6070766c7fe000,0x19856e0000444ae4,0x184540b00c1000,0xa0a0229215400405,0x8050424080281463,0x28ae057dc0bcb95,0x48f0ff4a7c38f20a,0x4048b088899894d8,0x963012c2020515c,0x8290520a41482b2d,0x22ac04cdd2c03048,0xb0b30988e9663012,0xc0257e44c4c04b18,0x96371663152c602,0x4758a909602060b0,0x1030538899b88f41,0x27a22242125b23d6,0xe229c44c5c478691,0x37737729e6ee823c,0xc47fdc34b4fe9858,0xd35f1ae7e34b4c69,0xffa00250001249e0,0x1800001844880948,0x940940025391000,0x8080a8891c084821,0x231916791cb93d59,0x22b91dd87db0d869]) = true := by decide +kernel
theorem c232 : R 232 8 (p [0xc0c0c0012041840,0x184540800300481,0x1492021400404050,0x40c0140a31814330,0x271e04f8ca9f39b3,0xbc7e1c7915222226,0x260258c44444cd87,0x58096152bf642445,0xcc04b0ac1626e2a,0xc548eb14445602c5,0x40c1927a7250ecce,0xcf8e4a0599d9b3c9,0x3672b34000000048,0x600000610001d,0xa200240049712,0x3d0022225f2400a,0x848c648665a48f8c,0x8f9cb49b3a158690,0xc000c24204000000,0x74080e90006001d2,0x2022a0405c40b78,0x16a13e742d86d50c,0xd09f1a1d26ce8567,0x7491111011111150,0x22282024ac4c041,0xac93010226360212,0x444958f4d90ed8f,0x8d8f9db4a87ac9b4,0xd29a4bfc3786e709,0x1bc378a8deb3d16c,0xe760db36786f0d4a,0xc4adc6e0d1b146c9,0xda3468d1ac52f11a,0xa46a91ac7308d931,0x468d1a346b14633d,0x352f43b2ff3e32ff,0x25b2ff3e72ff5936,0x3362068760744076,0x47770763411e688,0xbd1cd12418484011,0x47191f219f4d4b73,0xe3e3e7e3e7e42b89,0xa404882901035489,0x998888ab112bb112,0x6225841482b19632,0xc6480960524f2626,0x24d104664cc0489,0xa59134b2269680e8,0xe83683644ffc0fd]) = true := by decide +kernel
theorem c240 : R 240 8 (p [0x1d2770,0x2c40000000400a81,0x4804058800024001,0x2940162005444004,0x242d2477644065,0xa4ba91a388d82b86,0x9000000002627322,0xa01400144b4084e0,0x1009212001440,0x41408c81664015d2,0x5528cae942cbe57a,0x88b8299dd2000000,0x444de581400140,0x1402480e80001016,0x500101605171600,0x512580b40cd03340,0x96781ea84cdc44cb,0x1c4cd01a40474980,0x8111010220013010,0x4442023a40848140,0x81808b0016b6962d,0xf62d763436347b22,0x1ec4d65341a2394b,0x2220760244020760,0x4740030901ad1126,0x288a208c4474de2,0xdfe2cfd3d7899f86,0x2f8b2e26b3311602,0x66e860460acd008d,0x51104c8618230990,0x823522022241f3c2,0x2bc167c1338edf58,0x34782cb89a018019,0x8018404080033003,0x3208011105001010,0x9020c2021a40c0,0x140a19819a04f8c0,0xbf9b540b36742bc9,0xad2599a221a00b64,0x333434364016c861,0xb15a1b24c016c930,0x61a3a0af6de68892,0x24c4e08c49030769,0xe999da1ded48337b,0x40bda6cfb4d9e4cd]) = true := by decide +kernel
theorem c248 : R 248 8 (p [0x1251,0xe049511110012800,0x12800003080000,0x8092a1011d4227f0,0x21280146a1692397,0x22d72ea43365a44c,0xcb1c348030013303,0x14145c143c125f0f,0xfc0f7c139c097800,0x1d282872000,0xa0203a0668030,0xe90160115020a2,0xe0aa2c0427ce85a9,0xdaa4ba11eb429462,0x5694e774a22205e4,0x4444444a44444a46,0x44a4080026302270,0x21301e7028301971,0xa24e800024681254,0x40000012880,0xc049508102886,0x811d40a0429a4646,0x45ae43c6432644d7,0x64b1ca6c12012321,0x732212f92390793f,0x8ef93d8c7891c474,0x74747429ec630600,0x93dc74747419ec80,0xa361ef0d1b1d836b,0xb9ef2d7bdc27a9ef,0x2d7bdd9c95ef2d5a,0xc496c90cf2c82cb3,0xd8f56268ec4b2d8c,0xd881b1cf639ec721,0x625770049de3a3a0,0x9cfa389be008d87b,0xcf468d81a05edd84,0xbdcb5ef3dee92979,0xef7153bc8794b12d,0x32d33b320730b626,0x6c4c6d888fb12d3]) = true := by decide +kernel
theorem c256 : R 256 8 (p [0x40,0x80080808a7c895,0xc8a5c8a6c86ed869,0xc851c0000000088a,0x6c80850605050050,0x10516600511502cc,0x2020a282120c01,0x409c7815f7025ae0,0x4fbcaa47aa5a45e1,0xc780001900006242,0x5856085009000002,0x2c0a000022a3258,0x74280188b02f90a2,0x81242429b0c95367,0x2a45654b5e28db95,0x1a38a58e56691111,0x9226664258452e44,0x4ccc4c04b10c1224,0x306569311924a646,0x93132123ad1024cb,0x216031521c94d06e,0x2985c5303da63715,0xfdafd0000acc200,0x4452e401800240,0x83082b1c80505011,0x190aa002020a280a,0xa2c0028660515c09,0x6b813432b0362868,0x8f871e244a512744,0x95125449d3a74495,0xa2544a54a852954a,0x554953aa5297397b,0x9e99c1a199999f19,0x7bbeb89da1595b9c,0x1949f0de1bc51635,0x8f111bc37acf351a,0xd6c8d2365ab12bbb,0x3c36c8d42d46c51a,0x346b51b1468d1ad4,0x6c51ac46a91ac629,0x5d8d7af4b4cf4fea,0x1d97f9af97fa4397,0xf96997fa39b12d38,0x22006e2229324f21,0x728f1f319f277137]) = true := by decide +kernel
theorem c264 : R 264 8 (p [0x11111,0x1433012c202444cc,0x4cb13017a44c4c4,0xc04b389899491d88,0x8226580b0123f489,0xd99130b62606a4c6,0xc88a991fac0580f3,0x160304588c29602c,0xdcd044ac31186868,0x68686e28b68e8688,0x88832654a43a934b,0xda8765a6906a521d,0x4a3991facccd0d0d,0x580b3734197ad0,0xc4580ad868686802,0xd9c50ed1d0478ec4,0x4093300608a94875,0x2697b4c2c7dcc0d4,0xa67a93ff23f48095,0x2fb2024548899989,0x8a0aa9aa455a4901,0x6224548a81626ac4,0xc5cd4988ab134413,0x50b24f4e4b4998f,0xfd92d26676817251,0xccafd2222226660a,0x455b24c12c22a444,0xccc4d85444c4c54d,0x855c8498a8ab63d2,0xa68812495b3249b3,0xc93cb8a8bf24d0f6,0x8b5c92cb93348888,0x89998a9611522266,0x6260258560905024,0xc485889295e424c4,0x54b02b430189254a,0x8d8ab0192d272501,0xe2985c9303dab072,0x4b0cafdaaaaaa0a1,0x704951d61aaa0a17,0x2aa82d652df35958,0x4ec9e296fc4b7caf,0xd17f8b6f9a799b8a,0x7963901425f64048,0xa7c8899989889a91,0x568a40588935226b,0xd62b13568a56498,0x989a2098285fa7a6,0x63e90e63ff4c7d20,0xcced21cc7d1cdafd]) = true := by decide +kernel
theorem c272 : R 272 8 (p [0x808122a,0xf2622cc4058888ab,0x114fb11262024548,0xab1168ac4480b112,0xc0257e5264c4c4d1,0x4c1429134b226d6,0x47e969a41a43a059,0x147303f488809113,0x3301225f65844142,0x9155931166202c04,0x491056229b6224c0,0x449479313212c688,0x2242580b0123f489,0xa59130b2d33031af,0x48f2258607e91579,0x10102dcc4c444454,0x80b131310d262626,0x62364b11242c448a,0xb0d1a4c142c53d3f,0xa8771520e2fd2ff4,0xb8a8e687e800000,0x100006101157910d,0x915590fd9153f0b9,0x90afa22222222215,0x5860225225522521,0x942ac44440c0a4a4,0x44c0c0a440060c9b,0x896617a852df0a8f,0x62b658f934888889,0xa180961153911050,0xad0c4c55e9131313,0x12ce26260225bb9,0x4909602c564fd92a,0xbff4c2e4981b131b,0x927fe87e80006000,0x111539000600610,0x1020214019400444,0x14280080b30b88e8,0x100502fe604b3c09,0x6f814d3426562aec,0x3793588b334112b0,0xd0ccd0d04580c343,0xd6862c861a1bbbb,0xa08b158230460c99,0x527a6a50ecbfd20d,0x8a05a9faa51cc8fd]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (cs c0) (cs c8)) (A (cs c16) (cs c24))) (A (A (cs c32) (cs c40)) (A (cs c48) (cs c56)))) (A (A (A (cs c64) (cs c72)) (A (cs c80) (cs c88))) (A (A (cs c96) (cs c104)) (A (cs c112) (A (cs c120) (cs c128)))))) (A (A (A (A (cs c136) (cs c144)) (A (cs c152) (cs c160))) (A (A (cs c168) (cs c176)) (A (cs c184) (A (cs c192) (cs c200))))) (A (A (A (cs c208) (cs c216)) (A (cs c224) (cs c232))) (A (A (cs c240) (cs c248)) (A (cs c256) (A (cs c264) (cs c272)))))))
end Cp10u3d3
namespace Cp10u3d2
def R := chunk book p10u3d2 p10u3d3 280 10
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d2 i n := chunkSafe Cp10u3d3.safe ok
theorem c0 : R 0 8 (p [0xae4,0x2dd0a142853214c8,0x5128ce042b90ae56,0xa4b85722519c2b90,0xa156853377089467,0xa642990a242ad06,0x70a75689228cebb6,0x8cecae8cecae9feb,0xee8eee468ce09602,0x736aa9cd39aaaa0a,0x173889a73855be9c,0xd61aaa0a1728ce14,0x8b49bac256ad61ac,0x2e42d231e52d463a,0xc46fa3b478aedf16,0xa3e28ee947307c51,0xdd5dc0ac03e6d553,0x9a7355e6a8285c4a,0x34b4e7cab7d39a07,0x3aaa0a1702d231d6,0x11356918ea918cca,0x31a5f8946bacb594,0x268a51aedb2bb51a,0x51ae9a51cb9a51b2,0x7abb823805cd5ab5,0xead7ab5ead7b756d,0xd49706f4a9aea41a,0xd6bd5af56833bd49,0x75b752adcab518de,0xa31e57b772a31a4b,0xa8fb1caf7ca31a57,0xa92e95882da54936,0x28d69aebb6caed46,0x8eebee9aee469ae0,0x869ae0c600fa6891,0xa2968a5a38527d61,0xd2c16a45aa4fa505,0xf4ac52a9c295ca92,0x2a52d1a3470d1463,0x6b45ad1a28c747cb,0x105ba2d68a9aa8d6,0x93ebb7386d468eeb,0xee8eeb9e93e0ae93,0xe07e93e0068ce8ce,0x9fe8ce9268ce926b,0xe8ce9be94ee3e8d,0x694e9be8cea3e0a6,0x8ce9ae8ce92609e8,0xce09694e8ce94e8e,0xe8ceba6b4eaee926,0xc16aee08e93eaeea,0xe6afe8cedae9ae08,0x6aeeace9c69aeae6,0xba69aeace94ea269,0x3e07e93e8f6926b8,0x6936936ade936b0e,0x936a3f04ea3e9be9,0xbe07693606e936a3,0xe93606605ec16056,0xb86b16afeafec36a,0xce04eace046a9f56,0xaa55d54a7aa8d68d,0x68d6a3f5537d44d1,0xcd1ad37dbfdaeeaa,0x6f80fd501baa02e0,0x268d6a3f5526d1ad,0x37eaa4dab9807a91,0x805a91a3bd558b46,0xb51350758b0074e3,0x53b61b4e356753b5,0xa34e356749f5c349,0xf47b49f54f49f003]) = true := by decide +kernel
theorem c8 : R 8 8 (p [0x8a459146b224,0x649152a54a3391aa,0x8d6b5ea6aa4fa899,0x1aaa51ac8d52224e,0x4522e28919146b52,0xaf6a447d4a33a4ba,0xa791828d69bea6aa,0x4fa8991829169bf2,0x64a911b528ce460a,0x9aa460a946b22a0e,0x22f176a7fc546fda,0x957151bd4a35c511,0x362926c443d8a53b,0x110b6220f2440d4a,0x35d54df528d68cea,0x3ea51aeaa6fa946b,0xaa9be4489148b229,0x17248a9daa519c8a,0x55a91a39a9aafeef,0xde452ad4a3591aa4,0x51fc8a4587f9153b,0x54a339182a6a9182,0xa548c8d592a7699e,0xc1ea54dd33dbed4a,0x33a4fa3b9182916d,0xaea6aa4bae19182a,0x46afe1f699e9d6ae,0xe99e9469d6a0e99e,0x9469d61ee4541d3a,0xd69d4ad1ed4ad5cd,0x33c3cd3ad27e4ab9,0xa9523aaafea51ad1,0x9d44d4a35d557f52,0xa47566c993164c55,0xb92917b58ed4ff9,0x294ea768e7b52ae0,0xcddbe4a53ed46b93,0x543be4c5eb2522d2,0xbc3af6a7fc9e3b52,0xae4f1da1cf26aa67,0xb4dc90e34eb4cf4e,0xb47792947b54ed33,0xd28f6a91a6786fa5,0x7f58aa77b53fd27d,0x53e2a37a9dad1ed4,0xab49f5138a8dea76,0xb469d69ae95e8f69,0x5e9c699e1b7b54ed,0x2bc35f6a9da55ad1,0xed53b4ff61bdaa76,0x956b47b54ed2ad68,0xd4a9daa58a96292e,0xa51ad8a49a946b49,0xf0d36294edb6e3ea,0x51ad8a35a946b0cf,0x5295ea58865a90c7,0x62926a519d8a53a9,0x46762186a42fd4ad,0x3ad8ba7a7585da95,0x85ba95776293e9d6,0xaeea56a46a548d2b,0xc2cd3ad4dd4ad35d,0x2bd35d2bd38d3ad3,0x5d4ac2bd2bd38d8a,0x49a4faa7b149f49f,0xab6294e93ea26c5,0x27d27c29d8a4fa4f,0x82bb149f4935c362,0x93e93e146c527d29,0xd53d22d22d42d22d,0x25d22d25d61d22d4,0x7d70c27d25d47e83,0xe09d22d47d24d1ac,0x26d22c25d22d25d6,0x1d22d26d25d47d22,0xd26c24c23dd3c22d,0xd3c21d22d62d25d7,0xda6d62d69d48d4d,0xd59d4dd59d4dd86d,0x4dd59c20d4dd27c1,0xfd27d53d27d3dd27,0xd44eaaaa9cd39729,0x3754142e41ca72e6,0x81ee82dd0b906aab,0x85a073ca73586b0,0x85ba152ff20e2378,0x35d650905f82bb70,0x5f2e0afbc1477477,0x64f05303b01f9b55,0x55555869c855b88d,0xe7681eea9cb90ab7,0x2aaab0d390b594f6,0xb282a4bbd4c3ce35,0xe52b146f5db46f65,0x74775f746f64f46f,0x6574d703701b9a14,0x2850a142993266e8,0x5722519c085ba142,0x8533770893214299,0xa66e8572242bd0a,0x6525c2f91214ea91,0x304aa7fa33aeda33,0xb51a33afba6bb27a,0x49827a3383b80bcd]) = true := by decide +kernel
theorem c16 : R 16 8 (p [0x33,0x3333444116030658,0x9117b812a519d80,0xb11666822560cb19,0x812c659a1a08b018,0x32c1604b051ad0c5,0x90c1960b02582f2d,0xe53c7794c1923758,0xa95467812460b152,0xa9fea545d4abda94,0x7f4afeac432d48bb,0xb01622cccd0d0d06,0x58091173812a519d,0x80b01603cc580c19,0x22916c148dd812a5,0x19d828172cdcd044,0xac1960a46ec095a8,0xcec161a1a0cb0581,0x2c17850da16f2de3,0xacb60cc118130454,0xa8ba916f5223fb51,0xfc3afaa90c722202,0x404888999829092a,0x2d6d927890920255,0x2ac809152226660a,0x54d8550554d522ac,0x5648b3950172c548,0xd52a2b848a81626a,0xc14a9b0ab9a93052,0xa2b85b32a379532d,0x88b074a8c951792a,0xf72458d33d83e487,0x1a75845911012024,0x4848999829256a2b,0xed899e94649480a1,0x4ab20242b6444ccc,0x1482b610526a4558,0xcc51572a02e58491,0xaa54d518c89ac358,0xac64a9aa31b098a8,0xd655649829536153,0x1988b024a8a67a8b,0x88dabda678a9a67b,0x7da67f54eb0bb0a1,0x4285ba142993266e,0x85737526c4a33810,0xb742850a64c99ba1,0x5c89321429932251,0x9c0b913f0a66e85f,0x37526e28533756a8,0x59d6a05cb9467743,0x4677274674774776,0x4f0b708748b47752,0x39bdc3786f0de1a4,0x788b114f1af794b1,0x14b1a952bd35f948,0xa3f0de1bc286358f,0x111af7968d4bcb6c,0xf351ad6c8d2365ab,0x146bb227fd946b1b,0x3946a16a35ec5497,0x1af46a51af5aa4b8,0xd7b1525c6b11a946,0xb16a25635ec54bf1,0xac5889d8d4ac524c,0x6b16a8d695ea2e22,0xeaf61f68fe95fd52,0xbc2cd2bc4dc89192,0x4549153848d55245,0x4a4f9113322c48a9,0xc246ea922a48ed8b,0xb709172a62a98ac5,0x25d29d47e4b96315,0x8c5535519d4d5528,0xd693ebb621eaf68f,0x68fe8f706e93e8f6,0x93e15693f36891a2,0x968a5a38527d61d2,0xc16a45aa546b12f4,0xac52a9c295ca922d,0x48d1a3470d14636b,0x45ad1a28c747cb11,0x2ba2d68b5aa8ced6,0xaa946b49f80310b5,0x7b0f347f0db5cf49,0xf4b749f0a749f477]) = true := by decide +kernel
theorem c24 : R 24 8 (p [0x18e720e66609c,0x2046cc0e6417293,0x78e4ea49e3922917,0x90706bf0ee01c030,0x530c4e01c03854e8,0x14673a444d5597aa,0xc7f55eadc5d9ed29,0xd3cc23c0bd19d2de,0xaa9cd39aaaa0a646,0xaf329ce156fa7358,0x6aa82d662d1a7a72,0x70a558d1d39ac2e,0x42d6237d05ac206b,0xd13bc56ef8b15f1,0x4e74a367be2d9611,0x6056aef342850a17,0x850a64ca8599ba1,0x5cdd49b12042dd0a,0x142993266e857224,0x850a65ce1139728,0x533742f9ba936442,0xd12a260954674675,0xbb46762b46767b4e,0x767774f08748b19f,0x4b79a040810254a9,0x1923364409182060,0x810284ac92a440a3,0x3918206095024409,0x14bf024608146392,0x8529d0f946fda326,0x848a37a149352359,0x763f6a752364753b,0x4f3083027573d2ae,0x69b7448d14b452d1,0x4a8d6d48b58296ea,0x35a8f8cba5629689,0x15245ac122e68d1a,0x345ad16b068a31d1,0xa3b464e8b546fa3e,0x54a35a45a4faddb1,0xfb15d5db3da73a79,0xa4f83fa4fa5ba4f8,0x53c1828df0524e0a,0x35d5aa9be9be31f0,0x461e08bd8b9d5829,0xfe2d69562bf551bc,0x52d24d29d24d1ad1,0xad44d88d6bd5ed1c,0xd1fd1cfa86984fa8,0x9fd22222024040d5,0x226660a580463db0,0x8c12c20204860c98,0x8b3052a02e5b08c1,0x2a222ac42b6c148d,0xd2a6c2a02e48a915,0x622d158291ba5806,0xb6118258051bc51,0xc982953615319813,0x3812425e4545c889,0x39147f223161dfd4,0x33c26c8888888a90,0x16e60a47508c3b64,0x546f23a430644040,0xb73052a6c2a2222a,0x40589829536150d2,0x60a54d854cc46c96,0xa46e9521f2d9278,0x9501f2cf46b11a94,0x98c55178a2461fe8,0xff17ac517f4af097]) = true := by decide +kernel
theorem c32 : R 32 8 (p [0x12,0x244893a74e892b24,0x78cac113744894a7,0x4e89e284e958226e,0x9d127518c4951256,0x894634a8de27ca1,0x4a9268529f689f3e,0x4aa37a5497573d3a,0x523d5cd21d38d3cd,0x5cd36c2bd74d69f4,0x9123248a922a7091,0xaaa48a35a9223be4,0x589153848c152454,0x91db176e122e7691,0xda458a49a53a6fc9,0x73b58ed62a51ad1a,0xd4a35a9aa93eb2ef,0xaed4ee2ee2e9eeea,0x693e9ee93e15693f,0x35a916a85aa18a46,0x2a146b8b050c146b,0x4df1db42c50a9231,0x48c58245cb56b15a,0xc56b160b5463623a,0xed62b58a8ded7cc5,0x48b528d6a51ad1ad,0x27e00d92e97c72d2,0x1d2dd3cd27d39d27,0xc15d27c00ca952a9,0x865530d09543c4aa,0x55c9da3a726a954f,0xf9294e5519ca8e79,0x54c34ef2a878954a,0xb92564d52ace7255,0xccaa33a14e32aae6,0x878a5fb0d954a357,0x37b79290e55d3e4d,0x553b5132a946986c,0x169defa65528d33d,0x3be4ab9a77a51c95,0x732aaef2548d4adc,0x5e4a53a83a89a15a,0x7e2c16a563968569,0xe4ab9a149f92ae6a,0xe38f2529eaabfdd,0xba97f7525eea35d5,0x1c3ba37f7522ee8d,0xb8d9a858d5a85dd4,0xff4ab49749719b49,0x746b46b54f5bb63f,0x5cb73361f4cb4b35,0xc309f4c7fb55554e,0x69cb949baa0a1470,0xf329cb9a1bba0b4e,0x7306beab085bb590,0x6ab0d610b742ddc8,0x39042d01a1971305,0x6ee0b03c164782c7,0xe9cecee13607696f,0x36aaaaaab0d390ab,0x46ff0ed0ddd53972,0x16b0ed5561a7216b,0x282d21a0b76bce41,0x4a926c52a37adda3,0x7b15be9b23a37b3b,0xa37a6d84b81ba6bc,0xdcccccc12246dc08,0x103071ce66609135,0x40c14c3cc1380700,0xc1c722708e01839e,0x54950304ea45d55b,0xbaac575591d39d9d,0xc24c0cd29e6f164b]) = true := by decide +kernel
theorem c40 : R 40 8 (p [0x24,0x489467000a0c262,0x232c00a024482500,0xa3b8430804960051,0x2416002428284901,0x91502c2b04280e81,0xd0a3b84304a37915,0x6225856080513740,0x7bc2880848510181,0xdf81db0325565cab,0x3951cf2a43e96e9,0xe619e0a755555558,0x69c8532437826b0d,0x550533897e26ed55,0x61a7216b2a924ebc,0x85a2b416ead48b13,0x760a93bc56ef8b25,0xf167b4e36774c34e,0x70cb04f4939b8e72,0xe66609c020485c0,0xe639c727524f1c81,0x48bc82060c1cc3b8,0x72081839044e01c,0x3854e81e274889a,0xab2f5594eab53a55,0xc07b29a79863825a,0x33cdcccccc122408,0x121303071ce66609,0x4631304089467cc1,0x380700c1c729700e,0x1839e4aa9137608,0x1827522eacdaad4f,0x551ff4f54a74e70c,0x3477e3342b90b742,0x850a14c853214481,0x20f0b75ca4d8572b,0x525c2b93376e91aa,0x16e8520b0ab4299b,0xa16e890a642990a2,0x42ad48b0a7568922,0x8ceb2e8ce96e8ce9,0xa6ce690e9269e68c,0xe9ee17eba7554e69,0xcd579aa0af481f32,0x9cf956fa73440755,0x417332918eb0e51f,0xfa720518e0d5231e,0x5a463028c748c616,0x80d5112946b2ec7e,0xc56946aa6946f6e9,0x469e617608eaef34,0x8888e91105202d1b,0x58a9092a8cec0484,0x91522220a405898a,0x9096024248882965,0x812758090921eb20,0xbc4c54929546762a,0x58d97b6b1533748e,0x954ffe8a47580958,0x2474ea45c959792c,0xf2521d2dd3cd4ac,0x2de48fd9d3a94ea5,0x3a9709d829263ee8,0x548f9a13a3de7529,0xd4a926760a13a84e,0xa45d13a8de970d14,0x634934df1eba2d51,0xbcea14a74a852ad2,0xf94297ec479d2f9f,0x2c475d2a71acbbeb,0xcf1be9b23a71ae7a,0x71a7b859821a6be9]) = true := by decide +kernel
theorem c48 : R 48 8 (p [0xa73,0x586aaaaa829924bc,0xaa734e42a61d612b,0x56b0d55617216b09,0x5aaa0b59415695af,0x294ef1593e29e7c6,0x55d1bd7cd30d3cfa,0xb91e99a040810254,0xa912248e44091820,0x5c810254a910205c,0xa619502440910246,0x8173248ac8a1235,0x50f9aa93644a9182,0xa51ad1ad64d1ad79,0xd48db8d3cd9dfab2,0x7a55cd4abeb554e6,0x9cd561aa0af490f2,0xa9cf956fa73447f5,0x541680d0523ba720,0x6ad231d79f216918,0xf11be82e5035444a,0x51ac9f55e74a34f3,0x4a375b59b4f3eac9,0xe947342850a17085,0xa64ca8599ba15cd,0xd49b12142dd0a142,0x990a66e857244285,0xa65ce11394ce533,0x742a31910b476898,0x2560a7fab7a33ac9,0xa33af3a33af9a79b,0x3bba7b27a45a79e9,0x9b554e69cd555057,0xa46f994e69cd5556,0x5c0395e6918f2919,0xd39aacb40518e0e5,0xca0518ea8894bf4a,0x3667ead06946dde9,0x46eb6b36cefd51dd,0x28f4ad5af56bd72b,0x522dead7ab525d2a,0xd22f5af5cadc2f56,0xbd5a456b72b95ae5,0xee5cab68e56292f5,0x526def97a986986c,0x72d1629aeb27d579,0xdbbd7cd4dfaa9bba,0x9a9bc1be99b55554,0xe6b0d5057a44f876,0xaa9cd61aaf394ea1,0x3b4e6918e918e82d,0x65654a7af39529f2,0xa146346fa29525d2,0x8d64faaf3a51af9a,0xcda79acda79f564f,0x4d7d2448c523b48a,0x946b23554a3591aa,0x4464589152436448,0x5d491524264483f6,0xc552a171481f691d,0xa956452ad88f9c54,0x97dac768f1b14935,0x28d6a51ad4a35a94,0x6b49f6375635cb1d,0x34bb4c74b349f0d3]) = true := by decide +kernel
theorem c56 : R 56 8 (p [0x2aa9cd39aaaa,0xa171294bd39a735,0x554142e5579c2152,0xfe918f0a4e9cd79a,0xc216b2b2a31d6523,0x1d18a946ccfa523d,0x28f4a51a43a51f55,0x774e70df4773a752,0x9d4a752e13b8524c,0xa3d0a928b4274a1c,0xea53a5069524cee1,0x427509d4a8df452e,0x1a28c6926b0e4ff4,0x50d14634294ec50d,0x54a8c68530d893da,0x5463463429269538,0xd64facaf92faf9a7,0x1ae7a71f5eae469a,0xfa7b86f0d7bcb46e,0x7291bc37988d53c4,0x49df86b1e5a3738e,0x8de1bc349cf88d9c,0xbd96ce760db36786,0xedb3146a56292637,0x1eb91ac46e51b946,0xb11ac40f11aa52a4,0x58d42846b11bb46e,0xd1ac52bd99f4a479,0x2db71a57937a57a7,0xba57a3d993264cad,0x5ab7099bab4c9d92,0x4d664cbd5ab7099b,0xab4ca61a55ab4cad,0xc26518d6a5f993a6,0x5ea4ba31bd46333e,0x52bd4974a926b522,0xd2a49ed5a7d3a523,0xd69d21d35faad3e9,0x5a74db0d74770204,0xdd03740c10304ab,0x5231499c8d503048,0xa5581e20498c0dd0,0x2dde060956a44091,0x50703048a8381e20,0x60a83abf814a3bad,0xc65566c0a83916e3,0x2d3646aa45a8981,0x4a35074874ef25f0,0x29464548c0a83915,0x75076ef028df056,0x2d33c96c8a83a77a,0xd391507029464541,0xcaabb915072aa764,0x52ad41c95c8a83d5,0x57fbb752feea4ba4,0x5a35dd253ba49e49,0x69177491eea85921,0xa85dd4ff23749749,0x746b22746b46b54f,0x6334b35b74b36274,0xb34b35c3ea907f6a,0xaaa9cd3972937541,0x42929e5539735868,0x2d39034e6a88fc2d,0xdac835586918c2dd,0xb7720e2378522f0,0x34044c159382d070,0x628e0f54f3677eac,0x9fa66d55555561a7,0x214c927e5561aac2,0xe42d15aaaac34e42,0xd65057a5682dd329,0x8656a894932a778a,0xc9f15e7e2be697ec,0xee987d7ab27a6bcd]) = true := by decide +kernel
theorem c64 : R 64 8 (p [0xb56bd5af,0x5cad48b7ab5ead49,0x74ab72ad7ae56e17,0xab5ead62b72a31a8,0x5ac3ad73972e5cac,0x76b1aaf5cbd4c34c,0x34ac58bd4d75eb48,0x76636e35f353747f,0x53771753747f9b34,0xa956a550a5395bb1,0x54c94a72b04aecaa,0x12b72b758957c92b,0x24a9cac16a97e54a,0x8e2b58a564a55b52,0x97625168529e4a35,0xa14a78ac64a53b12,0x6b9294f2529d4ed2,0xd20d6dc99d2ed31,0xd32d4ed1cc000030,0x33388505001115d9,0x6050660661598500,0x9020c2c0ac721415,0x9040308081601821,0x4158e433208090a2,0x4048a9601821588c,0x6050e144043089dc,0xb00c9600502cce05,0xa0c093181d296e9c,0xe1de8ef99998e71c,0x893a04a95b81cc2b,0x3c12740e014bfc73,0x8e71c89c0380704a,0x49a5f206ee71c72e,0x50b102940894ab59,0x34abeaddeeb6957d,0x538d9dfab27a37cd,0xc03a00001414005,0x55e42402860601d,0x4a926158e49081d2,0x3a0788053b74000e,0x8501dc203a474028,0x505001010900a074,0xe9418513d03a5c47,0x40c9d4c323a0b50b,0x33a12ab432d6d5b8,0xd0b29875a3be6666,0x6093a04a95381838,0xe733118f1c893a07,0x3304e01c03071ca5,0xc0398e5ca127303c,0x52a45f149b03064a,0x53a55cd4ab77b507,0x47f4abea96e9ce1c,0xe8ee8df36aa9cd39,0xaaaa0af4a8f329cf,0x956fa73506aab2e0,0x1ca463f293748c79,0x4a7e9c8146383548,0xc79680a31d231e5c,0xa0518ea8894bf4a3,0x667aabce946d9694,0x6dc6b36d961c68ef,0xc6691110920a4148,0x99a2b012c03c5809,0x6101220241489898,0x963012c20a59489,0xb04b012c227f20b1,0x9480b013374b00f1,0x6b2c04a8b0123ac0,0x622b01030484894b,0xf22cce45a0c8b71a,0x5ba73a75a3b9129b]) = true := by decide +kernel
theorem c72 : R 72 8 (p [0x33333304,0x890284b9c0c1c739,0x99824481c03071ce,0x39c722700e661734,0x51bf00e237b5da05,0x1bf118c0a3789aaa,0xfa74a47a83a43a8,0x3b77ab9bdb87ba3b,0xa51e98885b0b7a3b,0x224f4746de530460,0xb8e16d98ec813d1d,0x1db608f318dbd8c7,0x8c62d73cf636f318,0x5b668c54ff8cb31d,0x67b6c45eda060f29,0xcc3c54af29edbdb7,0x94a95b6fcd48f25b,0x6ef52b2df52b7175,0x2b47bbb752feea4b,0xa45a35dd2dbba5ae,0x5a6917751aee965a,0x5fa85a5f95fa55a4,0xba4ba49a53a35a45,0xaa7af5a5da5da5db,0x13a5db0fae1a3ffd,0xfb55554e69cd5050,0xa5b7954e5cd505a0,0x34e6a82d01aa463a,0xc216ed3903569c85,0xcb9804cc15e382cc,0x775d6eea3facdb23,0xa3fafbcd9b555555,0x5869c855a5af9555,0x587085a2b5e6aa91,0x8e9c85a2b415ee09,0xa986f530f3889e2,0x55ea37af1a37b31a,0xcdaf9a5fb3da5fa3,0xfa3fafba33cda735,0x86aaaaa82992d3ca,0xa463a721530eb095,0xab4e6aab0e10b584,0xad5163d05a2b4156,0xe1d2ab78af1f1487,0xe290edc6be698701,0xe8febee9ff36aaaa,0xaab0d614632cf0af,0x4b2f2aaaa8b1e918,0xeb085a6b54e518c2,0xa5fd354aba0a97f9,0x728a37854c3ca587,0x9c68a5fa33a4db5c,0xa946bc690ecc6b36,0xbe6b36c8eb3690e8,0xfebef37481020409,0x52a46495f9102460,0x8172040952a44091,0x246a8172d52ac09,0x10295605cdd8ac48,0x8123c40a37912a45,0x2acaa45a91af1a43,0xb31a91bada9dbdba,0x3fd31a83e9507487]) = true := by decide +kernel
theorem c80 : R 80 8 (p [0xaaaaa7,0x34e6a82ad31fccaa,0xac34e6a9ed01aac3,0x4e6a9ee01c7a9174,0xe5ebd43e530d2894,0xc346f6134bf48754,0x75e74bf6a74bf62b,0x57b727e334081029,0x5606eb503164914a,0xb0304098d81ba62e,0x48c922048a55818,0x25529da987914976,0xa60e451ac0dd2fb6,0xb15ac52e7028df17,0x6c546b2a9fe452ac,0x8d5523fbf571c99d,0x2cc74dccd48d1cf3,0x31ce398293798244,0x81026360730c4f04,0xa3389039040d5c73,0x9c71c89c2253fc0d,0x503771cb92f7c038,0x71c952e3039840c,0x1135578eaa3fd547,0xf2638a31cf64747f,0x5f78334002828003,0x300088c5cb02833,0xc4c283300080b02,0xb3c8605066710ca7,0x2141840402801016,0x500901240430b00,0xc10ac72564b028b0,0x2816df0291e05bb,0xc0cd4ef7d30ff477,0xaaa734e6aaa82853,0xfcca72e55be9cd5,0x5519a02e6a9cf949,0xba7264c2e9c81729,0x5748df4669c81734,0xe42edcc46302260b,0x6fc148f82c1f75b8,0xd5cd9ed83e60d28e,0x6e6639c739824481,0x4260e073ce41e29b,0xf8e73048902240a3,0x7e6237e392a6078e,0x40a37f1a380700e2,0x3195da051bcea378,0x13a8d6a0edbeec69,0x1ea0e90ea0eeb6ae,0x6f6edf72e6947340,0x810204a9522451ac,0x8dd02e6aa4d91037,0x40812a5489523540,0xb92354097981da04,0x8d502e6aa4d91032,0x5891ba8524e48152,0x9165522caa45a45a,0x35af5a35a43b71af,0x9a43b3da4fa3ba35,0xa3fd59a001414000,0x2404d12ff21a5f,0x649416817b850000,0x2501202480a882d0,0xa21948de1948c614,0x404d610ca28de45e,0x61943309a8151028,0xde0f49ad924a1971,0x18c80d92ef24a051,0xbc3289ba54418a77,0xb6fcd48f4ef25f4e,0xf7d34ef2eb0fb477]) = true := by decide +kernel
theorem c88 : R 88 8 (p [0x2edd4bf,0x4c349748b467aa98,0x66a6916696917751,0xaee99fa5fa85a5fa,0x35997a4ba4b99398,0xfa33a35aa7ac1ae3,0xa5dadbadbae5ae5a,0xe1abdfdfb4e69cd5,0x5555050a6a7994e7,0xca4dd393269f4e40,0xb9aa9374e69cb9aa,0x726680d39a734169,0xce5055b94244c158,0x3ba91f7523eeaf3a,0x61b15abdb51f19b4,0xe69cd539aaaa0a14,0xd2f329cd393268f4,0xe40b9aa9374e6a9c,0xd39c2669c81a7354,0x16b282adca12260a,0xc1dd48fba91f7579,0xd30d8ad5eda8e6cd,0x326709932b56ad32,0x916b6e9972916936,0x7409932b4c997384,0x89948b33b32b4cad,0xba65ca45a4d9132b,0x5eadbaf7cc97a74a,0x9d8246aa49ac1a4b,0xa43b41af3b03b15a,0x4bb93a4ba69d59b5,0x55555586bca319a1,0x857a67f896a9cd39,0xaac34e518d61ccee,0x9ad53972152feb28,0x2a5fe5c46fa0b772,0x99be237d13336b45,0x28d60d23d98d66e5,0x7d66e78d66d23d5e,0xda8f4e9aaa734e6a,0xaa828532fcca734e,0x6aaa8cd01aa728c6,0xadf4e4ca45d39aa3,0x3405cc10a6579824,0x4c1613ba90f75dee,0xeaf3b53b15abdb51,0xa37cd5ab5ebd7ae5,0x6a45bd5af56a4ba5,0x52f56bd72b5cbd5a,0xf56b15b9518d42d6,0x1d6b9cab5ee5a265,0x6c529deb97a98698,0x745ea5629aeb0691,0xecc691ebcea6eaf6,0xa6ed4ea6eaf7366e,0x66666094a64e04a8,0x1839e733324e494a,0x7c03071ca37a4de2,0x37e09c038051bf1c,0x89a287ca61c94206,0xd132350758348f6,0x63577a9f5777ab57,0xb6a34a74b746f4d3]) = true := by decide +kernel
theorem c96 : R 96 8 (p [0x155555,0x55869c857a737826,0xaaaab0d392b45519,0xeaaa918e9c85aca0,0xb97130c4f90b772a,0x5389f3e509d4a358,0x34a766359b5e759b,0x64b59b48f57b6a34,0x679b4e6b0d555550,0x53272f8269cd39a4,0x63a72b522eb095c2,0x8df5554b68ad51bf,0xd2d4a552ad5a570d,0x613a7522f8b09f14,0xd34c348796b9574c,0x36a711f6574679a1,0x4181818018000044,0x726581419904329c,0x8661c78505050505,0x119012181845430b,0xc10ac720181824,0x830b02b118c0080b,0x28a0848510900a0,0x584c09c58176303d,0x4ab1f88db2b85025,0x120252a33,0x971c392505a07061,0x41414140768dfc04,0xd2318094a8ce4d41,0x28060600090c4a8c,0xe404943286612102,0x4a0f4908d24a8524,0xc1e9011a6f6494aa,0x3383d126ee4941eb,0x56139a90ed7ab57d,0x76ba445d95eaaaa9,0xcd39aa0ab70e9b9d,0x5579734e69c855b9,0x55869cd505aca7be,0x525d61e9ca1ab5e5,0xed652536b46f6134,0x6f5474a348746f9a,0x8dfd5d1d39c44d1d,0xe16c2988e8ec823d,0x1d0a794c11836f85,0xa372c29ec63c604a,0xdc3d9616f3d853d1,0xd919d1d1ca6228d4,0xb2519e306c70de52,0x34daf9495467e539,0x878a95e53ca794f2,0x962c273521f4f562,0x6cec5f5d88878912,0x2449d1274495226c,0x656089ba24d7c4a5,0x1277089c254489bb,0x84e893a24a892b04,0x4b946749b4a92625,0xa52a8ce97c95525,0x60a935b4a74b74a7,0x4d39a90e9c6b9e94,0xec7e20eba68ce96f,0x5555555869c85338,0x24d5eaaa82ddf217,0xc99bb86522ea82dd,0xa7216b282a5fd397,0xb5947519eb09d53c,0x584f8b25f1487d3d,0x78cd49364b103477]) = true := by decide +kernel
theorem c104 : R 104 8 (p [0xc83c55,0xff20e71ccc12240e,0x1c3bc524d37f38c,0x93c3c8206ae41ce3,0x44e25181c038952,0x8f00e71038853aca,0xe4912986956b0695,0x6ccf05edbe956ccf,0x24eb76a2ebb7c66e,0x4146f57fc83877f9,0x982448112073128f,0x38953bbc8206ae41,0xcc4a33a946aee571,0x28c0a83e293e01c0,0x38553acae2678959,0xb61358382f59782f,0x6df82f5939275975,0x175db4a39a06a810,0x204a9522548d5030,0x48810204a9523051,0x9c8a53813af029d6,0x48d5028df5537c8,0x8192a5646aa15a79,0x20549546723548d5,0xaa9be8d6b068d6bd,0x6cceb26b2eb76fee,0xe868d736acd3b74b,0x452d14a7674535d2,0xa33b54ad52a93a54,0xa3a2946a4f4519d4,0x9d28d35d53cebd49,0xdaa5a28de946d538,0xe8b5a2d538d2bdad,0x16aa0e95e756d529,0xe8a9ba33a8fa57d1,0x5376135836df5e37,0xfb5937fb5977fbd2,0xa2ebb69afa4e9d4a,0x57a963c54a33b152,0xc54b152a569d6a57,0xc54c1629d6a56a58,0xa94af4d753b54fdb,0x52bd3ad4ad2bd8e,0xd6293ec78b14a74a,0x762c58b149f61358,0x36df5eb6675936db,0x5976db5976db5db4,0x9f9a06e81aa040a1,0x2a4891aa060813a,0x3037509cf81aa44e,0x6c89cb9148b0354a,0x952272644091aa05,0x1bce1d0c94246aa1,0x37352a549b195357,0x23548d546bfbf52e,0xd20d2cd58d8fd1ad,0x6bf331ce41829bf9,0x8244810274607333,0x889c38f035700d5c,0x738e71c89c227081,0x48b03571cb9383c0,0x38060e1536f2a6bf,0x8044ddaa9a7551fe,0xaaa3b41b41b03b03,0x893be5c19b55554e,0x69cd5057a73f9955,0x4e69cd501a028df5,0x54172e237e39a463,0xac216ee546fc72e4,0x2e5cc022528d60d2,0x3d98d66faacda47a,0xcdb15891b2ba37cd]) = true := by decide +kernel
theorem c112 : R 112 8 (p [0x111d1d1d,0x50054aa5f474293e,0xb8e8ea80bd1d0246,0xc211b515c346c72d,0x5377abb90f1593dc,0xa56e1e23c550f313,0xab37b3372ef2c362,0x4f6c4f9d88f3b113,0xb3a7529d4a7529d4,0x2a4f8d0c14e34df3,0xb74f7cea53a94e9e,0xda13a84f5cedda27,0x518d2a31d13d3a2d,0x60a5fa4d9d4634a9,0x7ca31a14a74a853f,0xd1bd0a53b143c78b,0x146b4a92e9c7a74a,0x47975a43a71f54e3,0x4f71370634d7d2cc,0xc450999b92292199,0x2291a221228980c1,0x32186420a801074f,0x6df05c7079e4ee4,0x5f079703bf026644,0x8c922a48a922a48a,0x35a98246a9e59162,0x4549152454c12377,0x6c5531769153062b,0x963176b1528cec7c,0xa35a4da948baaa54,0xa35a35a948b48b49,0xf59736757b2df47f,0x26fea93e9ee93e8f,0x693f3720c1c3c7c1,0x28ce240e4103999c,0x44e1df81ab807338,0xe71128ce255dc0d5,0x3540d5c73055bce,0xdf00e01c2a74e570,0x889bb5534eaaf1d5,0x9acceb26b2eb76a2,0xebb7066e1e3e6418,0x225281c039999c72,0x89c0380728e01c0,0x382535e8a7f81ab8,0x8de06ae716a95ed7,0x22894bf5075836df,0x5e35075935079aff,0x6b76a2ebb68df344,0xa33891224ea33f12,0xa74a891224e893a8,0xce2609512544d112,0x7535c4a379512544,0xa16284495ab2529c,0xad53a8cea4ea45a5,0x3ac1a53af1bfdac9,0xa71adda53cd5175d,0xb4679a2608982953,0x5c4c12a94e2519ca,0xa538982244a51275,0x19f895128ce5449d,0x127449512544a53b,0x3128529512554953,0xaa4ea45a53acba53,0xb09ab9af1b33ac9a,0x53acba8baeda33cd]) = true := by decide +kernel
theorem c120 : R 120 8 (p [0x32000,0xc484b0284b90120,0x405814000045,0x464b0284f900622c,0xa12e4a049090325,0x4eeca9a3953038a4,0x76547fe28ab95417,0xccccc39824481428,0x26060e39c40fccc1,0x22408903071ca37a,0x4de62379dc3e70ae,0x285e231e1a380700,0xa37e792bb4ee1c20,0x51bced550759738b,0x48f5074875074f35,0x735531535d34a39b,0x9999773048902052,0xac0c1aa9bf8e720e,0x66091204481838e7,0x304890205cdd0305,0x19cfbf22e0146fba,0xadf8e4aed2a8cf98,0x48c1bb566d54d3aa,0x8fe5369e63f633ea,0x468ef566850a142a,0xd0a6429d02a96142,0xad0a642890a64c99,0xa25ead5a7568922,0x8ce8168ce6865fe5,0x9e92651e8ce3ee29,0xe0df1036392c7258,0xe430054aa5a01c74,0x741fdf29803d0361,0x2f251bc046a55354,0x6c71d4bc87b90f72,0x1e52c501ce1ccfcb,0xecb2d8945b11f362,0x7c6c452d1116a220,0x540344444440a888,0x9488889408886511,0x1ea205440a108800,0x7d6076e070605ee,0x7fe050e03de07be,0x28e0d68888888888,0x6418fed2911280ea,0x2222219404328948,0x8641004a041d3b33,0xa7ee74dfd29639d2,0x833a7b62860ce800,0x2468202d0000040,0x128800c080b4,0x80b1086816201f99,0x1d7919d9179913f9,0xf591e9d913f23ef]) = true := by decide +kernel
theorem c128 : R 128 8 (p [0x333333,0x48902050fc0c1c7,0x3907330489838408,0x903052ff304e01c0,0x3071ca5c0380524f,0x3c95525519ee914a,0xb1376acdaa91f551,0xfd38faa53a738bb8,0x3ba33cd2c2024444,0xc4c458590a4b1809,0x1228260225880b1,0x313141fd93433114,0x3b2286e44e5e4969,0x95792591217222e6,0x24489127449d1254,0x8a1b958226e89129,0x449dc28c624a8946,0x71377c9d12744951,0x2560897294fdc4a1,0x4a5519d2f92aa4ee,0x1c25609d48b4a759,0x74a74d35734872ab,0x4f34a765316f6574,0x679a000243000008,0x8304f10c01200044,0x40c248c101245430,0x4e10252084a0402,0x498aa19953532a85,0x6d4c3ca951c51ab2,0xa2d6444444ccc148,0xab61615824548899,0x989b0a889898a9b0,0xab909315156c2a2a,0xe5a184c499278724,0xd3e2985c929fda34,0xf2459e4a17e66666,0x91204aa1581838e,0x738e6609120700c1,0xc73c526f1cc1c138,0x8de073118f8a546f,0xc039c71cb943b40c,0x13aa17c509c0f193,0x552ad99d2ad23d41,0xd83d2adb2d5cd39c,0x58d1df8cd0004a18,0x74008830ef10c0,0x41f000222004a024,0x9086002564a84812,0x8d020266a8467266,0x96d504da983b5243,0x8a40ed457d111112,0xaaea2220020fa525,0x252205404a44a012,0x8894815000aa2020,0x361dfe1c7e207e20,0xde11f8920315b073]) = true := by decide +kernel
theorem c136 : R 136 7 (p [0x22fd5457aa8,0x868768d7551aeaab,0x9a19a91a11a91d54,0x6b5074074e353b4e,0x346b4e349f49f49f,0x49f46b51f51ffab0,0x7f57ad20d8cd8dd6,0xedbfd88d44fe8006,0x60664100220cc0,0x4530202441800248,0x107c808009012404,0x909010c403020260,0x28be04e8c098d814,0x5b2bb2532231c302,0x31f9999982448102,0x8b6060d54dfc7398,0xe5ce227e09467120,0x72081830731c89c4,0x1b035700c1827ff8,0x700a37e392a79e5,0x519f30914ab1376a,0xcdaaa8f551ff4f52,0x1f63f18b47783340,0x4861402298,0x661410000090c20,0x20e020253c548081,0xd2e428ae84e7cc5c,0xb6d095ba144b6237,0xe8461d1112911111,0x114d12912a9128,0x31112a912a9ca200,0x2202205404a0ec3c,0x7c313c44fc2b3c44,0x74a3763060f79999,0x9824e812a896060e,0x39c447ccc72e449d,0x38078a5fe609c03,0x8060e394b80700c1,0x82858a1493cc2078,0x894c34ab9a95691f,0x351fd2afaa71a6d8,0xbfb2ba37cd222222,0x8660258404889808,0x962226260258c5c4,0xca48eb1443012124,0x510c89cd912d7624,0x9ea486c8a1f9117b]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (cs c0) (cs c8)) (A (cs c16) (cs c24))) (A (A (cs c32) (cs c40)) (A (cs c48) (A (cs c56) (cs c64))))) (A (A (A (cs c72) (cs c80)) (A (cs c88) (cs c96))) (A (A (cs c104) (cs c112)) (A (cs c120) (A (cs c128) (cs c136))))))
end Cp10u3d2
namespace Cp10u3d1
def R := chunk book p10u3d1 p10u3d2 143 10
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d1 i n := chunkSafe Cp10u3d2.safe ok
theorem c0 : R 0 8 (p [0x20c1824ef049df,0x8c12432dbaa50e2b,0x754aee093bc11578,0x24ee2a70490cb6ea,0xc1aa6b7049df89bf,0x93f8a79219a193f8,0xa5d5147829662864,0xfe5c64fe5c627f04,0xd9cd3c4ecb8ccaf8,0x9f3d535b2432ef5c,0xb4bb9a4d61de9961,0x26b260764a64ee4e,0xe6964ee6c66c65f6,0x5f626e5764ee2664,0xee25e2565f64ee5d,0xe4ee24e6ce9666ce,0x2466b67ee23e6fe6,0xfe5de73e92e77e4c,0x687e97e79e4c68ae,0x4b67a7366f1e2497,0xc492cd2f893b96d9,0x3794394188d94395,0xdf1277117e249622,0x7c49dcacc43ca1f8,0x943885f127727f36,0x7e220e6a64fe2064,0xfe50e6b64fe1fe56,0x61f64966fe50e5de,0x4966fe57e1ee50e6,0xfe5661e650e6fe5b,0x67eea96887a49ac3,0xbd2fca4cb0c0dc94,0xc9dc9dcd2c9dcd8c,0xd8cbecbec3acaec9,0xdc39c9dc38c37cbe,0xc9dc36c9dcf9c35c,0x34cd9cd6c33cfdc3,0x2cbbc31cbbccad25,0xcdbfa9e1a659e796,0x7a29f542bd33490c,0x90cb6c90c9bc90c9,0xbcd8c90caeca0c91,0xc30ca0caec90cbec,0x2fc90cacc90c9bc2,0xec90c2dca0c90ca0,0xc2cc90c2bce0cd4c,0x9bcf9cd4c2ac29cd,0x4cd3cd6c90d2ccac,0xc28cd4cd0cafcacc,0xd3c27caccd0ca0cb,0xbc9ec26c9ec25c9b,0xce7d3ecdcd09d20c,0x24c98ca4cb3c0cc0,0x2c9dc9dcd2c9dcd8,0xc9dcbecbec23caec,0xaec22c9dc21c9dcb,0xec9dc20c1fcf9c1e,0xc1dcd9cd6cd6cfdc,0xd0c1ccd0c1bccad2,0x5ce5d06d01d64d15,0xcb0d14c0bc01ca4e,0x6d5aa50f54a0ea92,0x392392397dd52bb2,0xef06b2472bb4db49,0x7aa5760cf5418ea8,0x2f82d92397dd5277,0x2472bbaa4ee69e0a,0xe5fe0a65fe09f54d,0x9c91cbbcb8cd9c12,0xcafcc5cfdcafcd0c,0xc5cdfcafcd0c9ece,0x7c9ec11c9eccac9e,0xc10d36cbcc0fcd5c,0xec96c0dfa819817,0x93b93b9a593b9b19,0x3b97d97d95da4b95,0xd81593b81393b811,0x80f95d93b9f380da,0x5980b9779b38099a,0x19bf9a1995807a4b,0x9dba19a3f9299e99,0x29a15805803801cd]) = true := by decide +kernel
theorem c8 : R 8 8 (p [0xaaa734e6a,0xaa8285c124274e70,0x9a5d39ac3554142e,0x519c24ce4ef584a9,0x7d39ac2e42d11fe,0x52d23facac2762f1,0x1bfe22f7c482c9fc,0x53f88839a983d82b,0x80dd5539a7355e6a,0x8285c4a40f4e7c9a,0x5d39a203aaa0a170,0x2d11fd61123ff4e6,0xa88fcc91f94d89a2,0x3fcb59426293f8dd,0x8cb8bb93f8fd93f8,0xa593f86b9a985582,0x980be6665dcc1224,0x8128703071cc127,0x7c83998244811206,0xe39cc12240b9ba3,0xc791700c1cf3049d,0xcaed0304e973d51b,0x7aa2e75451c40c34,0xc29c1dcbfc13ea8f,0xbad5af56bd5af56b,0xdbab6e9398f9a552,0x3de3d6b5ead7ab47,0x9de939adba956e55,0xa47ef48ff2bdbb94,0x8fc9ccbec78f2bdf,0x247e949bdea526f6,0x29492d88ef9598d9,0x8c98b78a18939598,0x7d9598519598ed82,0x58099123248a922a,0x7091aaa48a92248e,0x3ae4589153848dd5,0x245491db176e122e,0x54c5da4589399419,0x7dc972c62ed62a49,0xc90c9ec6bc62c59,0xc4ec47c3dc32c9ec,0x74c9ec26c9ec11c7,0x3caec72caec71c70,0xcbbcaecbbcaed70c,0x6fd71c6ec6dd49cb,0xbcaec6cd1ed52d1e,0xcbbcd6d3ec6bd3ec,0xdfd36ccad80cfbcd,0x7d2ecefd10cdbcdc,0xce5cbccedd25e6c1,0x27782577060f1824,0x8648756a8d5d52bb,0x824ef0469e093b92,0x58d1c12bb24319f2,0x4319baa5df04aef8,0xf1243197ab06a95d,0xc136719324b28724,0xbaa57649631e5063,0x1650630fc460ea95,0xd92197d9779f7cd2,0x63d3d509d06c0fd0,0xcc9dc9dcd2cd2cd8,0xcd8cbecbec5fcaec,0xaecd2c5ecd8c5dc5,0xcc9dcbbc9dc5bcd9,0xd2ccd9cbbc5acfdc,0x59c58c57cbbccad2,0x5cd7c9ad0fc9acf0,0xd20d01cd5d1fe6cd]) = true := by decide +kernel
theorem c16 : R 16 5 (p [0x106,0x925c126f8248f54,0x8de0917c122321ba,0xb04b6c84ca1c81ca,0x1e08f79379419379,0x2392397791d8d58b,0xf8ad89b88d875861,0x847977835d555539,0xa72e49dea8285cc2,0x37a72e688ae82dd0,0xb94e6ab085a203c8,0x35586b085ba14a6f,0x20e411ebaca123af,0x473e08d3c115782,0x46622e1ce17e1160,0xce0575555555869c,0x855b8748be88aea9,0xcb90ab72aaab0d39,0xb594f6b282939bd,0x29fc835e52b124b1,0xcb24b1a315313324,0xb11324b2272b3087,0x630270a142850a1,0x4c9933742b912048,0x8c2dd0a14299bb84,0x4990a14c8533742b,0x91215e85324e617c,0x890a75489825490c,0x90c71c90c67c90c4,0xbcacc38c9bc2ec90,0xc87c17c08c2b90b7,0x42850a14c8532144,0x8121b0ae42b95a4e,0x615c892430b74285,0x5a14cddc2242dd32,0x14c85121568f3853,0xab44912431c32432,0x1724319b2db12b10,0xf0df2430b705b01f]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (cs c0) (A (cs c8) (cs c16)))
end Cp10u3d1
namespace Cp10u3d0
def R := chunk book p10u3d0 p10u3d1 21 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d0 i n := chunkSafe Cp10u3d1.safe ok
theorem c0 : R 0 1 (p [0x23c479,0x6311e5ec47913226,0x34c6985309e23c25,0x88f08e10c6988f3f,0xe0fd6583b06e5fc1,0x995b32e56ca182f5,0x5e0ac1382303e06c,0xb81301e02c03803]) = true := by decide +kernel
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
theorem c0 : R 0 8 (p [0x1019a19910101121,0x98909110a810a91,0x18204b3223222201,0x1222304096644644]) = true := by decide +kernel
theorem c8 : R 8 8 (p [0x446dc3008880,0x80490132131b7666,0x4404462224426686,0x6440404686644600,0x4040668664404042]) = true := by decide +kernel
theorem c16 : R 16 8 (p [0x88c0880888888,0x890908908888046d,0xd02a220222050406]) = true := by decide +kernel
theorem c24 : R 24 8 (p [0x20,0x1020200203331331,0xb7662628602c0064,0xa224240262444628]) = true := by decide +kernel
theorem c32 : R 32 8 (p [0x2440824444440,0x4444060000202802,0x4444840444244448]) = true := by decide +kernel
theorem c40 : R 40 8 (p [0x43,0x3331030030040030,0x100304003112020,0x2202222221333333,0x2313320320526424]) = true := by decide +kernel
theorem c48 : R 48 8 (p [0x24040a4002,0x22002200220000,0x24040a4046866444,0x6004442000000008]) = true := by decide +kernel
theorem c56 : R 56 5 (p [0x4000,0x20000000000202,0x2000020022200220]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (cs c0) (cs c8)) (A (cs c16) (cs c24))) (A (A (cs c32) (cs c40)) (A (cs c48) (cs c56))))
end Cp11u2d6
namespace Cp11u2d5
def R := chunk book p11u2d5 p11u2d6 61 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d5 i n := chunkSafe Cp11u2d6.safe ok
theorem c0 : R 0 8 (p [0x443374,0x700030040202420,0x1001433323334231,0x300300024000103,0x13100040109020,0x600422226224c40,0x48a098989b9898a2,0x221b308880931114,0x31113333011d6200]) = true := by decide +kernel
theorem c8 : R 8 8 (p [0x30d48a48,0x664226648a468420,0xa8000000058800c0,0x801008140884c400,0x8149000814000881,0x4048800004008149,0x8140008814048,0x8000048140081480,0xc08094880000400,0x8894888880005291,0x11100110a8ca2020,0x3005000100020002,0x80404004402002]) = true := by decide +kernel
theorem c16 : R 16 8 (p [0x84c,0xd2c2049332202333,0x400346460ac88088,0xc0c4444cc00d880b,0x1122024ccc4c4c45,0x58a98a9a269c1155,0x1016200102200,0x90460a0814888088,0x8855111111189111,0x111e82220233d447,0xaf5b028300009000,0x2220000022212180,0x404109408049322,0x222222222001000,0x20501020050060,0x40a0040a0044a404,0x4444444404444044]) = true := by decide +kernel
theorem c24 : R 24 8 (p [0x904888804c04c100,0xc360038011130412,0x277102041201213,0x22003204d0000020,0x40a02040a00460a0,0x814080090a3c1019,0x1191839120838172,0x1123003222210f0]) = true := by decide +kernel
theorem c32 : R 32 8 (p [0x21,0x31d7083a4c880888,0x9109088c0c00000,0x18000001801000,0x180dc4801583b9b4,0x3820310132222121,0x31d7084a48404880,0x888088c0c8888061,0x1111111112911100,0x211110092222222,0x2012411001220142,0x44a4444444244440]) = true := by decide +kernel
theorem c40 : R 40 8 (p [0x4,0x263ae10949080a11,0x1110111819a3b81,0x1222220210f00642,0x63ae109499080a19,0x20ca0232d4404460,0x669e6048888808c9,0xc01909955841d286,0x64832808c6508091,0x111819009558360,0x11123194042a4000,0x4404460088000822,0x83b040cccc14010,0x11101016b0200504]) = true := by decide +kernel
theorem c48 : R 48 8 (p [0x10909,0x1010001087a10522,0x420a844888884404,0x5880080081401,0xc088088005000400,0x10000dc4801,0x5822111111110911,0x1210a00871d8844,0x44484480b0890890,0x1c761a2211222220,0x87c2221410361171,0x3140230143014444]) = true := by decide +kernel
theorem c56 : R 56 8 (p [0x11a1a5871d6844,0x468440488016908,0xc15202088899805b,0x1016c23048809333,0x131311562a62a682,0x1f0474aa80000080,0x2000002189002913,0x2034011222220210,0xf004444440a88888,0x8881611291111281,0x1000003a22222222,0x22222054406220e,0x1c80804888843c08,0x38420122202210f0]) = true := by decide +kernel
theorem c64 : R 64 8 (p [0x330409622,0x426460a890458c88,0x444c884141b10889,0x885a12152010106c,0x440446004a4a444,0xa440a80815129128,0x807a222200014404,0x64025560d8048c6,0x5010a90001101118,0x102800001029008,0x1102800a9110000,0x849313013010124,0x2c4640068606000,0x6124c03c81b00088,0x8a99098eb841d264,0x4044404884844606]) = true := by decide +kernel
theorem c72 : R 72 8 (p [0x1c8c88841c10,0x1139008782050020,0x2020000000151034,0x770664480040a000,0x40a0200000002a0,0x4000000001200044,0x4000004400404109,0x4080493120160361,0x22112305442a2442,0xa444644206c26426,0x266042a242a44644]) = true := by decide +kernel
theorem c80 : R 80 8 (p [0x2022026,0x404488084c040488,0x50404808c04d47a2,0x2013824444444444,0x4444444844440444,0x4446664668224440]) = true := by decide +kernel
theorem c88 : R 88 8 (p [0x888981949b41,0xb62370fedb93b10f,0x6666462089b059f8,0x8dc01b86f7043d12,0x1fdc371128848244,0x628803689050d055,0xa088226c5722676c,0xbf53170005c911b,0x98089a191190cb20,0x1766644046804444,0x6e6028244444646e]) = true := by decide +kernel
theorem c96 : R 96 8 (p [0x1,0x9ba19182a3113222,0x203213724524321,0x1210540664a60044,0x80ec288404440488,0x36890c080080889,0x75e18a01209118a,0x3112090a1a0ab40,0x3444000042416420,0x2022407614420222,0x242240022200202,0x211113032936836c,0x46e1fdb743621e89,0xfee038494420122,0x3242241210341504]) = true := by decide +kernel
theorem c104 : R 104 8 (p [0x4488,0x8800809408004484,0x4840000002488a90,0x90002020120024,0x8080494012a414b4,0x84b23301f48a6664,0x88802c2422644400,0x404044443de07c89,0xf53de04c8781f446,0x4022e2220482422]) = true := by decide +kernel
theorem c112 : R 112 8 (p [0x8884,0x934b382b227d4119,0xf666646662089b0,0x59f88dc02786f704,0x3c1a179c44001400,0x4744164334415888,0x44646046c1c8cc1,0x184cc808ccd0c8d4,0xc0888088844c8411,0x1108801098800880,0x18088908c9131301,0x2233202001121192,0x2626024466404002]) = true := by decide +kernel
theorem c120 : R 120 8 (p [0x182000be98f06e6b,0xcd195b20e00dc0b1,0x1111280110129008,0x100080b1015a212,0x2333322341c78d4f,0xd8ae33dc003805ec,0xccc8c41114e29ff1,0x1b80671c8e269911,0x13302f6202c44880,0x9333131311562a62,0xa68823ad9800004c,0xbcc8004800101009,0x12400b44941019,0x12426088899979b0,0x122024ccc4c40588,0xab111d02d0d0756b,0x1640e02c4000404,0x40040e02c444404]) = true := by decide +kernel
theorem c128 : R 128 8 (p [0x11001163301,0x1120020222222322,0x2227016220022220,0x202200200221221,0x1241121042230102,0x1400000011009000,0x2220002020812741,0xf813222225252219,0x3a865129291011,0x292910c820090a08,0x2b5554142843cc07,0xf4e68285ca0b5872,0x8483b4e02c400044,0x4400444004404404]) = true := by decide +kernel
theorem c136 : R 136 8 (p [0x23a37,0x2014021230220474,0x4404444432c88c88,0x8000000440240008,0x8800080820e81009,0x262206c020426602,0x22240004206c0204,0x2260422204000422,0x2262602660222002]) = true := by decide +kernel
theorem c144 : R 144 8 (p [0x101d8008880,0x9088888888808888,0x159111111116a222,0x2220202373012270,0xdc2880960490641,0x1110111116802224,0x222223302220d44,0x4404444440444024,0x808480ec284044,0x484846444400444]) = true := by decide +kernel
theorem c152 : R 152 8 (p [0xd080cc8888088c0c,0x8888544488488888,0x8cc8800c909064,0x1827b03222240220,0x330244076120240,0x5660248464444004,0x4409e0d08889c848,0x80888886511102a2,0x2222de4448046260]) = true := by decide +kernel
theorem c160 : R 160 8 (p [0x80ec240480a9000,0x9148880888800889,0x13c901b9888000,0x206c1305f06440ae,0x40d0c80888808c08,0x8088816d102b8530,0xe1b09cb411101119,0x6822022232210530]) = true := by decide +kernel
theorem c168 : R 168 8 (p [0x1998198,0x9999a199a199999a,0x21b8894341231424,0x2124443401886044,0x8208482402426440,0x409a0100888c0400,0x504001400404,0x15c14082b96810,0x576702222305b602]) = true := by decide +kernel
theorem c176 : R 176 8 (p [0x112,0xebc402122140623,0x233341568800c64,0xc4dccc404c100c36,0x338012704244042,0x4022013024407612,0x240560248464444,0x44466666066868,0x22cc18d998999831,0x9440320277017040]) = true := by decide +kernel
theorem c184 : R 184 8 (p [0x4c8,0xd0d2e22191008911,0x202a454113442531,0x1113037d631ec53e,0x307b3c3621e89183,0xe3a211910a2013a3,0x443415688888684,0x8e8885e70911101c,0xe21a1ba0980b1315,0x22680c6466660dec,0xc4444cc1cd8988a9,0x6f2866262c62626,0x2807665c93012a48,0x10134359db227d42,0x598b460284440004]) = true := by decide +kernel
theorem c192 : R 192 8 (p [0x888093,0x4b387f227d42d90f,0x440449a59fa87b22,0x615c8787f40240f6,0x81dd83b9038ea121,0x540ec26624224444,0x9a59c3b90f227d42,0x9c3137d35ff4d1fd,0x2be43d0023ec9335,0xff4d184f2becc51f,0x6499affa68c3195f]) = true := by decide +kernel
theorem c200 : R 200 8 (p [0x8040486e602444,0x11fc0370a2204581,0x24198e04ea444044,0x445a008890088888,0xdd00488835111011,0x1111112019011111,0xb9809043c0761241,0x9884e3a0914cc20c,0x911011110c80222,0x3472219046460a08,0x80880888883510ea,0x2220222222219444]) = true := by decide +kernel
theorem c208 : R 208 8 (p [0x9c058800,0x26c0110100110011,0x1101118010a1013,0x9000084b8372f3e8,0x68127081c2419a2,0x3b83238b0198af77,0x3402232373014072,0x2437200322240222,0x2370023003320333,0x4333023032200016,0x201948084444]) = true := by decide +kernel
theorem c216 : R 216 8 (p [0x8,0xd02ad9a053c42243,0x1223141584320d00,0x5989091100f7cd22,0x7d447a9721e81009,0x34519db227d44598,0xb4e02c4000444400,0x4440044044044602,0x8404e40004224444,0x403de25e99f510ea,0x5d938200046913e2,0x4cedf510679d1211,0x1011291910003484,0xab0ea026c0f3f3bf]) = true := by decide +kernel
theorem c224 : R 224 8 (p [0x1,0x11086e10af822444,0x2004460042042822,0x2020002202002200,0x2002201a802cc579,0x20200544440444,0x444404824440440,0x440400222260638,0xecb0d88dc3fb6636,0xc43d121fdc743424,0x2241948083a90081,0x110d111091d11102,0xae222021a200a123,0xa2004c234440a788]) = true := by decide +kernel
theorem c232 : R 232 8 (p [0x44e02,0xc400044440044400,0x4404424424444644,0x4003de138c3a80b3,0x52ec42c8808ba53,0x29e68c5795fd0e08,0x815c008088140080,0x1889088480141038,0xb00010010010380,0x9081019000000000,0x300000030200300b,0x9002900d0e02c400,0x444002404400404,0x40440e02c4000404,0x40040e02c444404]) = true := by decide +kernel
theorem c240 : R 240 8 (p [0x881b,0x88918c82152220,0x2020322000900006,0x22a454000008a880,0x280311050a2820a6,0xc324448464889998,0x9808092233202002,0x10000112f3200000,0x220ac002020a2820,0xaa2c0225e644ccc5,0x488999888099e262,0x623ad0d024cb1560,0x225e644000c4580c,0x4c0400844489075c,0xa19909120c83041d,0x480424e02c400040,0x40040e024204004]) = true := by decide +kernel
theorem c248 : R 248 8 (p [0x12119226202c2446,0x6404004260244464,0x813e040000278800,0x110018909028939,0x6920502234334272,0x30100009a9e00008,0x4484814425d00,0x2800090000265e64,0x4c016800808,0x16941019124742a7,0x913372f3e8866842,0x266e6ee35edddc57,0xaa7b000307300932]) = true := by decide +kernel
theorem c256 : R 256 8 (p [0x2222220,0x30ab432888865011,0x1110c8200980814e,0x740985580b7,0x862000203a404,0x540a0aa222522221,0x90016e9488b5010c,0xa252219000120101,0xbc00000049115201,0x2024001808048009,0x6020125004a90191,0x2e59188913835812,0x3342301302311222,0x70a30246684e4602]) = true := by decide +kernel
theorem c264 : R 264 8 (p [0x380101012,0x900188b8ea214240,0x7092880440484808,0x4080044444328880,0xcd2d0ca219444044,0x4440443280864201,0x809a1a5c43313000,0x1041d002822848e8,0x68884488817e9110,0x5084c45c4c5080,0xc042ed1900000000,0x128130bf203a02ec,0x218800080e9011,0xd1250548a088b888,0x88ac013010b76042]) = true := by decide +kernel
theorem c272 : R 272 8 (p [0x39009,0x879401620202202,0x2202202202000000,0x43166001d7000262,0x2020802088240,0x23aec448c1510a8b,0x9001101201111111,0x1203e81af0fa051c,0x61c15f000000862,0x138030c000988000,0x8082008220100061,0x8162020520020502,0x702220224142222,0x5222206022522502,0x5225222d00440408]) = true := by decide +kernel
theorem c280 : R 280 8 (p [0x24828,0x6624806083b0084c,0x45d299a31966bc8,0xb9074018e0081408,0x18804044481fd1,0x863a3110cb46019,0x6088940888144488,0x8001ed108b89399,0x90aa71330702140,0x1174a631cd79a322,0xe41c638200211077]) = true := by decide +kernel
theorem c288 : R 288 8 (p [0x4c89075,0xca0999089120c834,0x3041d48042000026,0x5e64002400080800,0x490102d28032248,0x4c1111332f360244,0x4999898988ab131,0x1d6883ab580b0342,0xf3888002008e82c8,0x66882b1000000044,0x240008880008082,0x49d20124c0001c0,0x80080085048148,0x8808888888864911,0x1102a21009444420,0x40a8155065118ca1,0x7423130144204042]) = true := by decide +kernel
theorem c296 : R 296 8 (p [0x211926202c4,0x206200000022012,0x4440004041074,0x804930070162000,0x2020001270162220,0x2171010922020202,0x22005a00002438,0x300010a102,0x8900284407634202,0x3402446423522022,0x223333222341c785,0x87d8ae33dc00b819,0xe4444cc33d829016,0x224404999898988a,0xb15315345411d6cc]) = true := by decide +kernel
theorem c304 : R 304 8 (p [0x445044080084,0x846489880b111010,0x108000000897996,0x10001016014,0x19c2c0225e6404c,0x48840840c44444bc,0xc809109098889111,0x1111119111101111,0x11119111111190aa,0x222322240932c888,0x8888886490ca2222,0x210622221022019c]) = true := by decide +kernel
theorem c312 : R 312 8 (p [0x11001001,0x211112f3202020,0x200042242324c40,0x588040c4444c4058,0x488cc80400844448,0x48b41018808e8210,0x1002200000212203,0x3311231121110962,0x2260400002020422]) = true := by decide +kernel
theorem c320 : R 320 8 (p [0x11080882a,0x2102222102103011,0x22054444440a0888,0x8888154888840884,0xc088888888648ea,0x2222221022221050,0x44a00a6326508c93,0x5131302200220201,0x10002110016927ee,0x476c8c3b17b28864,0x44485488808440,0x80c8800000044bcc,0x800000882b000808,0x28a02a8b00897991,0x31016131011d0042]) = true := by decide +kernel
theorem c328 : R 328 8 (p [0x6426e,0x48a486422420a80c,0x44024000,0x88800080820e8100,0x926206c022400240,0x4404e06444232c4c,0x4c408000044448c1,0x408100111080b100,0x282220020120020,0x2010300022010221,0x1123050220404044]) = true := by decide +kernel
theorem c336 : R 336 8 (p [0x69600040,0x40400044400080,0xd2c110001291110,0x8000801111110006,0xda52205404a4a444,0xa1809480940c000,0x36c00880e810d72,0x201200444102dc08,0x4932000db00440a,0x200444202020020,0x221ae40400404408,0x815111110086ba22,0x20544a024a440a80,0x814200869a00000d,0x344004444040a460]) = true := by decide +kernel
theorem c344 : R 344 8 (p [0x39c00,0x3080808000898490,0x225222222000e744,0x44a440a008894809,0x488140021808ba08,0xa0719311100400b7,0x622620221c64040,0x404408815111110,0x871a2220544a024,0xa440a8081420086f,0xa00000df44004444,0x40a460000000220,0x1200044400040410,0x7408049322252222,0x20034b4a44444044,0xa444a0c44a404a06]) = true := by decide +kernel
theorem c352 : R 352 8 (p [0x4402,0x400088800080820e,0x8100926000000c00,0x200000022200000,0x226202c266021d6,0x4408c436c9111111,0x100075a252522054,0x4a44440a1809480,0x940c0003ac030080,0x880000007582000,0x1000252101090066,0x62262a4c4cc490c3,0x8c88873b11133010,0x1016020111410df2]) = true := by decide +kernel
theorem c360 : R 360 8 (p [0x3374323054226,0x46404024206c0204,0x2264042242044000,0x426262642664021,0xde484880000003bc,0x100801000000191,0xa189089919120988,0x1200010005,0xd800100000011009,0x22200c0203a41,0x740804930000001,0x1109012024000888,0x80820e8100926]) = true := by decide +kernel
theorem c368 : R 368 8 (p [0x3cc0113888,0x889b00b08808a208,0x881b00882a021021,0x2102000211113111,0x2012150202210360,0x2221012221131313,0x2133011120010011,0x540404242040004]) = true := by decide +kernel
theorem c376 : R 376 8 (p [0x1911,0x1980658100161141,0x211130321021313,0x31130f34832c44cc,0x8d050031d8181099,0x809000910a107980,0x201010220502001,0xf4421e648c91056c,0x799af28e56cad907]) = true := by decide +kernel
theorem c384 : R 384 6 (p [0x440,0x2400088800080820,0xe810092622423244,0xc4c0488cc8080048,0xc650ba18980a1002,0x1111131013301110,0x3112119226202446,0x6404002262604442,0x2042620022026022]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (cs c0) (A (cs c8) (cs c16))) (A (cs c24) (A (cs c32) (cs c40)))) (A (A (cs c48) (A (cs c56) (cs c64))) (A (cs c72) (A (cs c80) (cs c88))))) (A (A (A (cs c96) (A (cs c104) (cs c112))) (A (cs c120) (A (cs c128) (cs c136)))) (A (A (cs c144) (A (cs c152) (cs c160))) (A (cs c168) (A (cs c176) (cs c184)))))) (A (A (A (A (cs c192) (A (cs c200) (cs c208))) (A (cs c216) (A (cs c224) (cs c232)))) (A (A (cs c240) (A (cs c248) (cs c256))) (A (cs c264) (A (cs c272) (cs c280))))) (A (A (A (cs c288) (A (cs c296) (cs c304))) (A (cs c312) (A (cs c320) (cs c328)))) (A (A (cs c336) (A (cs c344) (cs c352))) (A (A (cs c360) (cs c368)) (A (cs c376) (cs c384)))))))
end Cp11u2d5
namespace Cp11u2d4
def R := chunk book p11u2d4 p11u2d5 390 10
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d4 i n := chunkSafe Cp11u2d5.safe ok
theorem c0 : R 0 8 (p [0x51028524094,0x3a080012801,0x25200a04a4950f9,0x24a74b909111135,0x26852c4858909111,0x1e862622424c485,0x89892b212ac494ab,0x72d92dca64d52222,0x226668a4c484888a,0x1989888989898b90,0xa1aa4c1529311583,0x295c931d842c74e8,0x20500002052200,0x220020520573120,0x1d44000020000000,0xaa3e4049429204a0,0x1415d04024012,0x85051025200a0a4b,0x879282524a840929,0xd24bc848888b1111,0x4311313113330125,0x622200360a002222,0x22a405a14b452624,0x24445480f4313112,0x1242c4c4c4c4490b,0x4922bc949b90b1d3,0xa040950244080391,0x62302440d500302a,0x409102440c942450,0xc902a50c952460c1]) = true := by decide +kernel
theorem c8 : R 8 8 (p [0x118,0xf8000027000007,0xa001000250004a40,0x3640804004001c00,0x15c408000800009,0x4803b881823a2003,0x839028a3b923a192,0x1220820002000005,0xc00148002de8040a,0x8020404024008200,0xb0000000a204c026,0x40940e8000780054,0x31002504a4840280,0x8129012512508400,0x2881429204a0,0x7400002ba0800128,0x3d02000a4a484092,0x9d2e420000144028,0x81429204a000001d,0x400094008129012,0x543e4929d2e42444,0x444d0a5a29312122,0x22e8626200b2242c,0x4c4c5c854d526242,0xc86497294b8590a1]) = true := by decide +kernel
theorem c16 : R 16 8 (p [0x5102852409400,0x2ba0800128501,0x252000a4a484092,0x9d2e42cccdcd0654,0xb21b01822d0c459b,0x9a0cb05822d0d110,0x659ec34372de5bca,0x7bba008980304791,0x93b8100210680d26,0x400084e5ad1001c0,0x9cb5028892c21054,0x8804484402208000,0xe820000080404,0x402002000000a00,0x1bc4001442800289,0x512000aa201449a,0x81514a4358902521,0xb1623a3a398c7429,0x1f8e8e833ca63a0,0x6c009f3d1bc3548d,0x8ee5aa794f7153bd,0xca40000128025a2c,0xf650a40000004f41,0x2504a04094800,0xea5242049509721]) = true := by decide +kernel
theorem c24 : R 24 8 (p [0x222522255,0x15a22200013a525,0x252205400a44a2a1,0x2888800551010190,0x10280000028038ba,0x2221006200510102,0x205000000,0x2052054010000020,0x5002586200444400,0x20000000aa3843,0x9881280000501d8,0x620003a141500401,0x4143528101251249,0x610801140a000004,0xa4800440a023208,0x14040880000484b4,0xb088880b0388081,0x292201112020222,0x4440544d0c040000,0x2a8e10c26204a0,0x44000282a1880002,0x8288080128572502,0x24a2492c2122220,0x244ccd1498909012,0x228662a62226260a,0x4498808d424c4c50,0x652b926130858489]) = true := by decide +kernel
theorem c32 : R 32 8 (p [0x81400,0x66010028090,0x12b102020001000,0x205000000205205,0x4310000020520543,0x1022022000010000,0x551c2184c4094,0x282a18800028,0x2881290050572502,0x24a2492c21040a0,0x40a480040a00,0x2040640a40000f00,0x2000040a000000,0x40a00a8620000040,0xa004b0c408888000,0x400000015470861,0x3102500000a03b0c,0x4000141440401414,0x3528101251249610,0x8001140a0000040a,0x800023281400880,0x4000968b0d801,0xd00220c3bc430009,0xc00088801280924a,0x8400808128d02026]) = true := by decide +kernel
theorem c40 : R 40 8 (p [0x1545c860,0x1110250a3ae42,0x8000188812850505,0x512512004040352,0x8101325040a00000,0x440a0200004a8088,0x8149c8195600040,0x14409881280,0x543100005010,0x1000572502024a24,0xa108205000220500,0x120060025224400,0x800684e0a4d108,0x901602391980212a,0x2773034411111133,0x3452624244450cc1,0x4493115226262a62,0xe424c1498a0ca572,0x4c2610b660000011,0x40a000000440040a,0x71720200040a00,0xa262004000020000,0x220014a708613101,0x100000a0a8620000,0xa07172620084f0ae,0x170202022480c11]) = true := by decide +kernel
theorem c48 : R 48 8 (p [0x2222222654447a10,0xa511111113a111ea,0x222023d447a8f511,0xebde42a4000008a0,0x5000002202205010,0x205002526204400,0x20000000a2184c,0x4481280000054310,0x5010252000ae4,0xa0404944942140a0,0x40a4800440a0,0x20040a0002f26204,0x4000020000000a53,0x8432188088000050,0x543100005051102b,0x20224b40282b808c,0x808089203044001,0x293801102800801,0x280288000199410,0x2200000300001100,0x3200000242000000,0x9c0800004802526,0x20000020240a0000,0x2f040a400060404,0xa440000200222000]) = true := by decide +kernel
theorem c56 : R 56 8 (p [0x22,0x222804ed60d80444,0xc80540d8044c6500,0x8a83602202230000,0x20500000020500,0x5431000002050025,0x8620444400002000,0xaa3843098812,0x80000501d8620000,0xa0a20200a0a1a940,0x80928924b0840008,0xa050000020504000,0x2050001205002200,0x111111160de626,0x2226a584c4d58989,0xa9163568a4c4d59a,0xa161b1586b124a94,0xb88808902f201011,0x1310125226ee00,0xa201440a149,0x25000000ae82012,0x94280812900052,0x524a84929d24bc85,0x1108a22222242222,0x222223d440644426]) = true := by decide +kernel
theorem c64 : R 64 8 (p [0x3331,0x1642662b08124cdd,0x84cd761024999a1,0x8cd19182c4413214,0x8324c04204932146,0x3302460a40cc0064,0x444415ab3d901685,0x2c4c4848882901e8,0x62621248482b1313,0x1319242c84ef2d26,0x43c858aa12222222,0x602045c440584444,0x517a18080ec98081,0x920462668622000,0x22c0800000058800,0x40c080884c4cccd,0xcd0d0b5809170383,0xaa592d80b3734341,0x960b02582c443419,0x67b0259ef772de5b,0xc7796c1982302608,0xf31593013200140d,0x821acc8888c6644,0x40581c4400584c44,0x405844d5a1898080,0xdc00888980080b08,0x8800b098080902a2,0x2012500222226800]) = true := by decide +kernel
theorem c72 : R 72 8 (p [0x112040a000000,0x40c00002040a2040,0x430040a00222222,0x6852c485a2911117,0x4312162a44485898,0x90b125e5aa6e9312,0x162a4878abd64284,0x8a05000002052,0x4002205010020500,0x2526204400002881,0xa1d81d101d811d1d,0xc1d8d0479a22f473,0x401f830902622866,0x6662284ccdc91450,0xccd0659a10899082,0xa00333371168685a,0xc048b81c1d52c96c,0x59b9a1a16b0183a,0xc06221a18cd9ec11,0x67bddcb794f1de53,0xb608c1d823ccc56,0x1c4d760c4c668d05,0x352006a20123198,0x22133334342d6024,0x58ce0ea964b602cd,0xcd0d0b580c1d6030,0x361a18cd9ec1167b,0xddcb794f1de530b4,0x8dd62b0760891007]) = true := by decide +kernel
theorem c80 : R 80 8 (p [0x122413c0,0x88304c10c0120,0x4440c248c10124,0x24a8010104250201,0x24c00000968b2782,0x50285200000027a0,0x800128250204a400,0x752925424840b90,0xa22025a202222222,0x2252220222522252,0x2002220011111135,0x26852c4c484888ba,0x1898849121626262,0xe42a6eb121643279,0x4adc24c550911111,0x1016114101611111,0x4313010212c0408e,0x4405844440064888,0xa013a3830902220,0x2445088414184a11,0x121226646320580d,0x804948918ca02102,0x1922022310504c02,0x22228053a60d8044,0x4c884141b108918c,0xa021511332305020,0x20d8049510111800,0x8888a014e9836011,0x132210506c422463,0x28085444cc8c1408,0x836012544044600]) = true := by decide +kernel
theorem c88 : R 88 8 (p [0x602662b28024cc,0x1024081b09980888,0x9808010071131152,0x3d44228888888c49,0x9532a65ca0a68899,0x5132a19444cad951,0x1011b2a23d7ad814,0x1911111111ea3dca,0xa680c8451111112,0x191111ea23d04447,0xa09cf511ebd62a55,0xc911111333052c2b,0x5b24f1222a444cc,0xc14a988898982953,0x15721260a5455cb3,0xd2a63312608aa800,0x8100102822000020,0x130203d6044444,0x444aa72948888007,0x5112929111011292,0x91112802a2194a2a,0xc404b42a4a060000,0x3a01400018004000,0x240080300048011,0x103001000222223d,0x4444402428888151,0x11011102a2220222,0x565a7516a322d06]) = true := by decide +kernel
theorem c96 : R 96 8 (p [0x73315813,0x2011122410d66480,0x1a448888008c6600,0x5108d0c561c7588b,0x89196a4190e3a855,0x8906410ea142202,0x4423054042a48088,0x8e8e8e5b0454c61f,0x1d62c9704419e3a3,0xa396c19e3b0646c0,0x2ff0d5235d8e1ef2,0x91af7b94f2d52c87,0xcb78ef2d52c87cb7,0x94f1de524445419d,0x98ac1b00889910,0xa81b108809230540,0x42a22202c0c68c14,0x8483601252460a8,0x8548c66005108d0,0xc561c7588b89196a,0x4190e3a855d0c890,0x6438ea3422024424,0x1940483290104444,0x44cc0bec14b00b15,0xb611825840488093,0x33052a6c2a802405,0x809105b2a6025405,0xcb12160a54d854c6,0x618ce04925222222,0x6852c148ea1bb76c,0x8ac4e4748a911343,0x5232d8464890b21,0x2a64255c48596c96,0x7b2a63a5487cb2de,0x53c7492911131301,0x422249064880b08,0x888914330102b930,0x102c444220220422]) = true := by decide +kernel
theorem c104 : R 104 8 (p [0x22226202c22081,0x24058444450c4c04,0xb18081ac8088088,0x280480000001110,0x1160920120d4,0x830490103110140,0x16bc402e151a24c0,0x5909808409682644,0x63304c5508b18189,0x82a2424233150444,0x24027a706c022264,0x26bb06c022262a8,0x48544c8c14000929,0x2215026223001121,0x40262b06c0222246,0xa80854440489008,0xe836013221503622,0x2022319801324731,0x580d4b04d089cb41,0x12a1132202717715,0x646329cb438ea157,0x3242d40485a9c1c4,0x44444ccc455a4911,0x5222666262226262,0xa62ae2a8416c98ab,0xd689304554cccdcd,0x45a16b0122e0707,0x54b25b0166e68683,0x2c1604b058886832,0xcf604b3deee5bcb7,0x8ef2d83304604c11]) = true := by decide +kernel
theorem c112 : R 112 8 (p [0x11085004b8ab43,0x19b19c472980e3a9,0x16394c4703b8752,0x440409240206f880,0x28500426129880a0,0x802e2ced88421ae2,0xe366f4d80734206f,0x1a508468d9bc3468,0xd2048a1b08342a11,0x30d4a6224acccdcd,0xb54b27b018682ac,0x459b9a0cb058686c,0x88832cf61a1b96f2,0xdeee2bd06608c011,0x3006391908810210,0x68d268440004e5ad,0x100088144495096a,0x404090448440a223,0x2405000045028000,0x102909030110280,0x8010280129312001,0x4404000022402717,0x6c0224404222400,0xa808548cb50a818e,0xa15112215021d446,0x2222226660a585,0x60b649e244548899,0x982953111313052a,0x62ae424c14a8ab96,0x7a54c6624c1252aa]) = true := by decide +kernel
theorem c120 : R 120 8 (p [0x888172dd40a,0x88b5111009c5d02a,0xd6eb40a811688888,0x48f50ca1947acf4,0x4a22233d47a88080,0xc36ce5800221ae2e,0xc77cc77010fc4434,0x2128de52346f2901,0xa9468d00201a946c,0x1110d44408f444,0x8b08744444440a8,0x8894888894808888,0x81070880000e6888,0x815109102a252252,0x2222012205444424,0x444404442407f444,0x2d29c4888000decc,0xcdc45a08b41152c9,0x6cdcd0d04580c116,0x3110d0c66c0608b,0x38bf7729e53ca794,0xc118230460883df0,0xde1b9c246f0de2a3,0x7acf45b39d836cd9,0xe1b6588d4ac587c6,0xe0d1b146c9da3468,0xd62358a5e23548d0,0x3ca48b818d931468,0xd1ac794a9e662b07,0xb20779ac4c660e70,0x4c346c70d6622022]) = true := by decide +kernel
theorem c128 : R 128 8 (p [0x2222,0x20222222a0044410,0xd48092941301028b,0x24c040826d80828c,0x68d00ca10c565085,0x1c0dc0848c6612e,0x448cdc13e91cc560,0x352c743322021131,0x7214404e2e6429c8,0x548cb783892a305e,0xe6330e3bc4958986,0x914e1ac5616426f8,0x25c9b910118886a1,0x641acf42248d1a43,0x40b0d8928351908d,0xe2b08c646f290e3a,0x34a91908d01ac859,0x88b321338b845126,0x60936642021b10cd,0x65919eb42544044,0x606662b0e6646bb0,0x481acc8803491101,0x18cc01986849a70d,0x62b0b347bb9991ae,0xc38898b8aa202112,0x33d40427a8cf4680,0xd24a8c1468d63301,0xa946925e6ba70640,0x2246804440463300]) = true := by decide +kernel
theorem c136 : R 136 8 (p [0x8888a013c78360,0x11132210506c4222,0x46328085444cc8c1,0x408a836012544044,0x6006666e68685ac0,0x48da5c1d52c96c05,0x82bdb9a1a0cb0581,0x2c146c4116832cf6,0x4b3deee5bcb78ef,0x2d83304604c11e67,0x8f0866440424481a,0xcc900351101212c0,0x2cd9b82bd239e3c,0x6a582e2bdc83638,0xd01396c43324b384,0x11232d40425a8cb7,0x8388ea305ee84b0e,0x3bc47611a1e3c38e,0xb0d2465a80855108,0x906410ea12202231,0x94042a48884b0813,0x4444445009e3c1b,0x888999182a1050,0x6c420a4448c65010,0xa88999182810106c,0x24a88088c004444,0x15644ccc14849578,0xf6c93c484911582a,0x4558cc962f2a6125,0x4570913330529676,0xc213c4c14a9b0a98,0xcc1181247421a18c,0xe1a08c7053b42243,0x103019223ac3523a,0x27c68244414333d]) = true := by decide +kernel
theorem c144 : R 144 8 (p [0xccc,0x84ce2e11449982fd,0x9910106c24194632,0x102519ec342233d0,0x812888088c0ccc56,0x4c4880903599200,0x6912220231980330,0xd0bf4e1ac561668f,0x7733235d87171526,0x21a8510108919ea0,0x213d467a34069254,0x60a346b1980d4a34,0x92f33b5832012243,0x70222023f9803333,0x21338b84512660b7,0x66644041b0d04592,0xca33d08128cf621,0xa1920ca33d08128c,0xf51011181b998ac0,0x9891013a06b32400,0xd224444404633000,0xbb661a16e9c358ac,0x2cd1eeee6646bb0e,0x2e2a5cc5c5506c71,0xa020d7a448cf5010,0x9ea33d1a03492a30,0x51a358cc06a51a49,0x799e3c190091206b,0x32700d4440484b00]) = true := by decide +kernel
theorem c152 : R 152 8 (p [0x862b266,0x48441a00040c66,0x44c88888c568819e,0x88886511102a2220,0x2221940440bc8809,0x1066191a1f3c3a8b,0x4322024322022202,0x432419467a102519,0xea40433423438b87,0x1d66852d10880910,0x4623832d182c4114,0x8330d08809089064,0x212a240414347065,0xa472901a97ba21a1,0x108898b90a221123,0x2d4e5bc84b5196f1,0x2305ee633ee24a88,0x8d0c661c75a21a11,0x12223831d2120cc,0x4442202241980880,0x1348863308130508,0x575e0d80445c884,0x641a2bd0889830d0,0x90a8890c20002319,0x200f486633041,0x20444444d018ec48,0x5b22b13910619110,0x1e862622424c4858,0xa98a9a49256242dc,0xc67258cf9e9252aa]) = true := by decide +kernel
theorem c160 : R 160 8 (p [0x11101,0x1111101202228202,0x82024a5034980810,0x69b0129ee00b6fe4,0x8e62b01a96219239,0x682258222e428808,0x48cb5010a9196f04,0x152305e0e6424dc4,0x52398ac06869c132,0x472d044b0c448809,0xc4c90b501190f423,0x5ee521c760a9182,0xf07321e695702262,0x44007f8266480424,0x40463300e66e2291,0xd09e0352c4332202,0x413371148007f22e,0x66bb4e425a8cb783,0x8805d18cf7319871,0xde222ce8e11cc044,0x88359069220203b8,0x423455f871d6822,0xa50cb5210aa0a210,0xe94230743014842a,0x48082240cf222528,0x8444444048808a08,0x8092c11012581ac0,0x4a49808129ee0422]) = true := by decide +kernel
theorem c168 : R 168 8 (p [0x2288e3a450c,0x55a1884c43455fc2,0x31db147347430188,0x82131110cdd12438,0x1b3b8038e9206783,0x700107041d0206ce,0xe2ee8862b0c000c,0xe920407400000e81,0x1d2000c003a4040,0x748a8101d2e205b0,0xc771618ac1110091,0x19183911990998ac,0x2049331324194046,0xac34980a1012202,0x270721106b836100,0x5061d825058,0x87881900d70000a0,0xa282c03200141440,0x58141415c05815cb,0x788966715e53ccc5,0x60c8044890359920,0x6a2202319804234,0x315871d622465a80,0x85508906410ea142,0x20223194042a4808]) = true := by decide +kernel
theorem c176 : R 176 8 (p [0x353,0x86b15859a3dd1c88,0x365cc134a1112321,0x1a03492942161a88,0x88c85010a9068d6,0x3301b346f331580d,0x1a81d0352006c322,0x22200da319831331,0x142662b081244c05,0x986c22305081284c,0x4846943230526021,0x24892c332419404,0x60834404460640df,0x242440400041a348,0xb98cd2cad8221a1b,0x63539ea71170d444,0x4a401a946a2d01a,0x978000806a5e0022,0x21a358cd99099bec,0x20e973432419460a,0x1025182b32202220,0x2220223033321337,0xd841d26686485a8c,0x1420ea3056644044,0x4044404460646863,0x30e3ac361396a024,0x1984483208751a11,0x1120ca024194808]) = true := by decide +kernel
theorem c184 : R 184 8 (p [0x7319872043224,0xd864801a88803e8,0xc660ccccc45099be,0xc203dc99ba111828,0x4094864832808c11,0x7110c90649808409,0x260db44044606e60,0x674763b2262b0878,0x1acc363869010131,0x5fd08026600eb310,0x1c5643cc000818cc,0x8a18ac0000000480,0x6000006100001d,0xa200240049712,0x77801010103d92,0x75b1dd9862b064,0x244440e364601a8,0xc66108d0c561c75,0xa1991010889196a0,0x2151434220223198,0x824a910c6610260,0x39d8ac06a0201220,0x71b24b980d446330]) = true := by decide +kernel
theorem c192 : R 192 8 (p [0x7,0x34ab811224332400,0xd444046330000000,0x231db4092a000202,0x6020030202d,0x60405adc05880451,0x2206c7472983bca6,0xef4777473b1c51e,0x53147a148d1a3528,0xd4a3508d4a346f25,0xe53c8794f741122e,0x61ee7529d4a7549,0xd427689d4b4429e8,0xa1a2c96952a14a85,0x2a15285291703623,0x881b1d1d1ca616f2,0x985bddd0a7a39d8e,0x32f298ca3468d1a3,0x5e8d7a3528d7bddc,0xf60891703e4aa592,0xf94f3de53c979487,0x5ad7ab5ead7ab54a,0xdcab5ee564f7b942,0x8f2bd7af5ea57af5,0xea522e06954b3158,0x32011224073b3240,0x6fa220231980337,0x1148e84f01a96219,0x910108b98b88a031,0x7a02704791232d40,0x4204b465bc1c4046,0x8c17b98cc38ef111]) = true := by decide +kernel
theorem c200 : R 200 8 (p [0x22402,0x62b06c0222222028,0x4488088808cc8,0xc140a52c1b00a906,0x8006000600001101,0x2000c00c6c020000,0x4544140040580d05,0x8055444804c560d8,0x448000448808880,0x8cc8c140a81b00b1,0x68055539aaa0a17,0x320d39aaa0a1732a,0x8cd01581737423eb,0x28891000cc720199,0x4008830300e8101,0x220c0012c004e580,0x4008883021c08098,0x2800003e8001d00,0xfa019c004000,0x444081400800013,0x5002900002811000,0x8100111080680056,0x390c00cc82004441,0x8158e4282800088b,0x268531907172cc,0x222c0c07f02026]) = true := by decide +kernel
theorem c208 : R 208 8 (p [0x112013c78360,0x111131230542a06c,0x42324448484c8000,0x4885409888c00444,0x444ccc14849578f6,0xc93c484915282a4c,0x54a98a9511333052,0x9676c213c5498295,0x15c2d8b609532d82,0x30748e94337081a4,0x731580d4b1c50cc8,0x808444c5c8510108,0xb990a72119465bdc,0xc661c77892a319ee,0x6330e3bc49488888,0x9a03fd829092ac56,0xd927890922a444d0,0xc14a9b0a8880b121,0x60a54d854c54887d,0x953152a02e596f31,0x9f1d24a444444ccc,0x14b0ac16c93c488a,0x911333052a622262,0x60a54c55c55087d9,0x33d2a63312608aa9,0xa08a343b5871d61b,0xcdc48906438ea312,0x3301083ac508dee8,0x8c66018a9182c043,0x1261a45386b1585,0x9a3c4dc8808c4435,0xb22023243d40464,0x3d08c146f290e3a3,0x4a919e8d01ac8489,0x98ac1b00889000,0x891011101199182,0x814a583601620d00]) = true := by decide +kernel
theorem c216 : R 216 8 (p [0x900aadc184,0x811212826c246320,0x54800048488c00,0xc04ced650049820e,0x8103633011110010,0x3041131151110140,0x262b06c022440422,0x220288088808cc8c,0x1408e83601620d00,0x22221244ccc86290,0x85911333012c6222,0x626024950d562a49,0x46932123a860b125,0x6431260929254ac2,0xeccd110d005b219,0x9a1a1b0ec016c8ac,0x4f0d16cb4356802d,0x9160c3476d843c76,0x3990a166ad586c18,0xeb13085b34083934,0x2231926282a08402,0x4988911d2622602c,0x491044454444804e,0xd60d804444cc8c15,0xa81b108c9132210,0x506c444044404460,0x2222226660a4750,0xbb5b64562723a454,0x88999829196c2324,0x4c64a98495713052,0xa6c2a63312604925]) = true := by decide +kernel
theorem c224 : R 224 8 (p [0x60606000902012,0x40018c20e0418018,0x2408a4905608b80,0x101014101387d122,0x11340276b06c0246,0x32808544c804d760,0xd804c804d760d808,0x8088c0081400021e,0x8148040088140,0x548880000400448,0x4c560d804444440,0x5000088880a20222,0x231230542a06c42,0xc41a004804ed60d8,0x4448c85010a8888,0x90a0002202322144,0x58362270032133b5,0x840926485a808c15,0x8908099101120210,0x8addc1b08889009d,0x1c18481101222424,0x8c15010829101222,0x8646320580d80544,0xc804141848121223,0x11111140294f06,0xc02202448808448c,0x640a81848138b932,0x11506c024244600]) = true := by decide +kernel
theorem c232 : R 232 8 (p [0x8888a01,0x38b8360111220212,0x3194042a264022a0,0xd8088088c0044450,0x9dac1b00889910a,0x81b10918ca021513,0x2011506c04404460,0x22202804c560d80,0x4448000444405101,0x1101199182814a58,0x3601620d00222240,0x271706c022024448,0x808448c650a8184a,0x151113231942a061,0x285488088c00804e,0xd60d80444c88540d,0x8848c65010a88999,0x182811506c0210f4,0x4044600222222666,0xa4048ccbb62961f,0x2024226444ccc148,0x2b610522632758bc,0xa984951102be260a,0x54d854c6608c0922,0x2444449b0889880a,0xadc99c3c089842c0,0x80809c98808a9311,0x202026606668006,0x12500419a18bc181,0xb19a009a49401226,0x11b002008222276b]) = true := by decide +kernel
theorem c240 : R 240 8 (p [0x2222226662b27891,0x52226660258c444c,0x4c0492b125e424c5,0x48e9582cf48eb218,0x93044244b4966688,0x812d9005b2199a1a,0xb64016c8692362,0xb4356c93085b24c1,0x86843db610f6d8e6,0x2a558a9504f22222,0x26662b2789115222,0x6660258c444c4c04,0x92b125e424c548e9,0x582cf48eb2189304,0x4244b4966688812d,0x9005b2199a1a04b6,0x4016c8692362b425,0x6c93061ae50536c8,0x684bdb790b358e6c,0xc62a558af38e6609,0x120700e6609c0380,0x738a5627c6b9c40e,0x21da04e9512b61f2,0x2222127402c06c22,0x26442a62262460a8,0x54c85444cc8c1409,0xaed8092922152223,0x2211110919133311,0x56c93c48909308fb,0x31515692444ccc4d,0x76c55c1864c5455c,0xb112a687f3822aa6,0x24260210259847d8,0x911891109891182a,0x2242305227fb6244]) = true := by decide +kernel
theorem c248 : R 248 8 (p [0x432343a3871d6,0x88284e5a8090b588,0xa10a303732202244,0x1908130904241b21,0xca2222d4445a888,0x88808b591033d110,0x1189101196a21933,0x24c8311120138b8,0x3601101224404280,0x244c24e8544c050a,0x8889182a02151221,0x5026223002013c78,0x3601113221503621,0x113091a121513230,0x5000212f2442a04c,0x4460040a00012f00,0x40a40200040a000,0x2a04a44000020000,0x642678f081244ccc,0xd023e8c8c158898a,0xa101132230504128,0x9010844ff60d8444,0x4444ccc14b0af16c,0x93c488a911333052,0xa62a2024c4858295,0x315721260a5455cb,0x3d2a63312608aa88,0x888899982961582d,0x927891152226660a,0x54c44549890b052a,0x62ae424c14a8ab96,0x7a54c6624c1252aa]) = true := by decide +kernel
theorem c256 : R 256 8 (p [0x4ed8ac089,0x20011399aec06a03,0x19820500009b8202,0x5220252200000000,0x1500006001020500,0x2200022000220,0x2502520000110160,0xd24029d706c0222,0x2264204054444040,0x5c4d848489c01cf6,0x60480c48904c9003,0x511101398ac11011,0x121a010099988a13,0x4a7840922602cc88,0x826648c64980840,0x9227178684262a10,0x249926a230311201,0x3d38360111123214,0x42a2240008442a0,0x6c46442a06c44e00]) = true := by decide +kernel
theorem c264 : R 264 8 (p [0x2b1c8600001116,0x6056390a00c0137,0x2024581814194e4,0x28298c8017966000,0x97900879601c201b,0xe0404cc5604804c9,0xdc8808c660081,0x4000081480000088,0x8809409480000004,0x440804c560d80444,0x48c15010a8888808,0x9da3050002137440,0x46442a06c4463300,0x2226c22222642040,0x4748888090101010,0x31014eb937d02ee0,0x66660812040d8ccc,0xcc44088899a80103,0x400361401001a444,0x4c56018019801840,0x4083003300332080,0x11105630d8010106,0x9020c2021a405f,0x6892013158360122,0x21123054042a2e4,0x6442a06c44800]) = true := by decide +kernel
theorem c272 : R 272 8 (p [0x733d981203122,0x4132400d4447b300,0x22004cd40b100,0xb1002010280,0x2180b100282102,0x1111110126a4c459,0x82950172d8460951,0x101226660a58060b,0x611825844558846d,0x8291ba54d85405c8,0x799364195302b953,0x317c319c01d901bd,0x55539a61ba0b742e,0x539aa7354142e641,0xaac216845f20d077,0xd035d02381f93321,0x3315840922602cc2,0x76d1251182840942,0x62235a648c649808,0x4092202f66648328,0x8c1439d10111998,0xcc1b1ab4d9ecc090,0x189120991aec06a2,0x23d9803158317720,0x3133220214230022,0x71a03198130d229,0xc35c5c2cd1e26440,0x466221a859101192,0x1ea02321e6460a37,0x94871d1a4950680d]) = true := by decide +kernel
theorem c280 : R 280 8 (p [0xe6e426481b,0xc03500000000028,0x30a0812800005051,0x41000250a0a20200,0xa0a4ae780e9210e5,0xa094b028b3b84fd1,0x19919a06c00d0044,0xe66e0813f64e0466,0x4eee684e5a1189c,0xb413a9101113bb91,0x991a220680d06662,0x2c04cdd0c08c159a,0x11aa220990c3046,0x1321440444444228,0x888888c888888888,0xf51019111019999b,0x9a1a16b0122e0707,0x54b25b0166e68683,0x2c1604b058886832,0xcf604b3deee5bcb7,0x8ef2d83304604c11]) = true := by decide +kernel
theorem c288 : R 288 8 (p [0x6622c04cdd04,0xc08c15920c823544,0x1301321046a44044,0x4861a1c35b8119a1,0x86911a08d00836b9,0xa3823106d2202220,0x41d88261bd0d0410,0x25801a0893741180,0x8c44824048832cd0,0xdc11dcdcc08cd0c0,0x9dc75a3ba04a7573,0x4774114ea4404446,0x6668686862318c05,0x88b7343434630586,0x86868c6aeb8b68e8,0x23d445cc197b1095,0xec1932ccc04c3618,0x982b34441321860,0x8c2642c0808d4880,0x888cc458099ba180,0x99bed9a0990b0461,0x235220222333373,0x434311812c059b9a,0x1a1a04b058886868,0x12cf7bbba04f2d23,0x760c818822460c99]) = true := by decide +kernel
theorem c296 : R 296 8 (p [0xc,0xccc461a1a188c630,0x166e686868c60a46,0xec4434346337df34,0x7411ea22e60c8188,0x22460c99660266e6,0x81248c159a001a89,0x90c013214646a440,0x4446622c04cdd0cc,0xd004cdf64c858230,0x99182a1332233333,0x133734343046230,0x566e8868608c460a,0xc0808d4880888ccc,0xd0d0d0d26318ab37,0x44343463051ad0d2,0x61a31ab9a3a04f54,0x973065ec4257b064,0xcb30133743023056,0x68646a62642044c0,0x8d4880888ccccc04,0xcc35a09a18231182,0xb30d8826430c1184,0xcdf6c08d408d4880,0x888cccd0d0d0d263,0x18ab30de862b0d18,0xcdf70c461a1a31aa,0x4b91ad036048da92,0xe60cbd884af60c99]) = true := by decide +kernel
theorem c304 : R 304 8 (p [0x702324430ab83,0xd9a2020a9f047377,0xd04ea866e9229e0,0xf6609d5c9c29609c,0x28e8808888888888,0x8881082968888889,0xcb5111111386a222,0xd5a9cb516a272d45,0xbc754a2222520544,0x440852828e894815,0x102a272252522220,0x422d45b4e502a576,0x22d44e40e8806886,0x8e0480ac405a2483,0x7024054288888143,0x446666868a6030d0,0xc45850db9a2982c3,0x186868a6a8686e5,0xbd5cd1d01612c630,0x58c866e08e6e4046,0x6604e68e08129d4d,0x9d4880888ccccc,0x4580999981182c34,0x3430460364443430,0x461305646a440444]) = true := by decide +kernel
theorem c312 : R 312 8 (p [0x60266153860460ac,0xd008d51104c2bf0c,0x1184cdf608d48808,0x88cccdcd0d0c4631,0x80b3734343463052,0x34370d0c460eb463,0x51173cd1d027a88b,0x9832062089183265,0x99988a1133743113,0x37db341036444132,0x18628024c8581b09,0x119a1a118112056,0xc06a334033449686,0x466868608129151,0x91009148808884,0x442be444429e4044,0x88084c04c2b6c40d,0x840488444444c4c4,0x85888a9110ab9312,0x16c2424434982bd2,0x6c27ac48589b090b,0xd6c1a858285222a,0x20244c4c4c484a88,0x2913d993131212a2,0xa632369829256c20,0xac4c485886930d66]) = true := by decide +kernel
theorem c320 : R 320 8 (p [0x33337116868,0x62307580b3734343,0x409603110d0d0459,0xef777409e524630e,0x168188224616ade6,0xee81366468881a03,0x4058d09999a1a188,0xc1d602cdcd0d0d02,0x580c0d8686822cf7,0xbbbb94918c385a05,0xa089100785ab5998,0x8b30133743013409,0xb343230588826430,0xc10249908b1b5213,0x3001a27772332344,0x4240d41634666228,0x4ccdc91490cc9148,0xd1109144c060990c,0x30b19050088e8e0b,0x7aa00a98c3e8e8,0x522c71cb600f5405,0xe8e81a86028da1b5,0xc346c72de43c7796,0xf2de93c5794f1d3b,0xcccccc4580999811,0x82b3402354443430,0x461321046a440444]) = true := by decide +kernel
theorem c328 : R 328 8 (p [0x223a3a14f47429e,0x12c587e008b7c747,0x4740b5f1d802346b,0xde1a363888d0bdcf,0x796bdee42f796a9e,0xe3bc454d5e5ab791,0x90126b1bb23cdea2,0x7ed5ec67048048c8,0x5cc8935a2d8de6f5,0x1676af63388e8e8e,0x8e853d8c60c01167,0x8e8e8e833d90146c,0x3de1a363b06d773d,0xe5af7b84f53de5af,0x7bb392bde5ab7809,0x901a0206c4300234,0x4298068688e048a6,0x822cc060231b8122,0xa21982a144223411,0x8061ad1d009065a0,0x8b449608c66848a8,0x866a440444662284,0xccdc91450ccd14d0,0x84c04990b2105400]) = true := by decide +kernel
theorem c336 : R 336 8 (p [0x888910902913011d,0x6173066cf697b663,0x766ffd3d5aa8d9ae,0xd1180980b0172204,0x30c390143dbc49fc,0x31f8d91f86938633,0x87b74632ccdd0c4c,0x84884c061809144d,0x868b863fd3d61abe,0x18ce18dd0a00b140,0xc3c4214112314219,0x26882680e9bcc8e3,0x58ff860fb4f357f3,0x199111310bfb1310,0x1202504c4c4c4c4c,0x502f64d0d8446691,0x68b92c7e2eed5646,0x27c8b19911130122,0x28262626e6262888,0x86c223f48b59fd67,0x353d48b419163382,0x417322426e649ad1,0x6c6f345bfab57b19,0xb3334012666022e6,0xd0c0c113629ae1bf,0xe6b1bc0b5c7586af]) = true := by decide +kernel
theorem c344 : R 344 8 (p [0x4,0x140101303731dbbb,0xb69b1db63b1db41b,0x159222207069a0b6,0x376ff827d2d26d76,0x8c8c04c058091021,0x828343dbc49fc31f,0x8d8f78693863387b,0x746e04848d2e46c7,0xf04fa5a4d8cd8dc8,0x90a00c4412211222,0x40548a826884a628,0xe9bcc8e358ffa09,0xf862f9abf98cc908,0x890b88921098819e,0xdda4fd98fd9edc6c,0x8fb349b319910122,0x22e622202c04444c,0xd359a2d98fd98df,0x4f566af663322220,0x244450c444cccc04,0x75881beb359b369b,0x7d63b66b6683662b]) = true := by decide +kernel
theorem c352 : R 352 8 (p [0x3333444531586869,0x2c336dd114c161a1,0xa1a29aa1a1b9ea16,0x7b6ae4ad1d262499,0xc312604898485a0d,0x343b03921a08a07,0x632323203090e82c,0x2288864408e86ee,0x400e6440086ee4a0,0x95c89cc9c591c648,0xba3a4c71121437dc,0x441221122440bd93,0x4425314074de68b1,0xac7fc327c32fd13f,0xcc668d1108888911,0x2f6841d379a2c6b,0x1ff0c7f5c5f44ff3,0x19a2047437720073,0x220043770c982577,0xc7a27716471122e,0x8e931c4c84cc84c4,0x908ccd0f6f127f0c,0x7e363de1ede1a4e1,0x8cd9b92091b4b91b,0x1fc13b1be9693633]) = true := by decide +kernel
theorem c360 : R 360 8 (p [0x848893670,0xc6bd8dfacd157633,0x4641ab4407136379,0xbd5c4c54deed8cc6,0xad120911268d3b1b,0xce1f59a29ec66001,0xc008914001053498,0xdc991c868cbaf0a5,0x9357911111343131,0x10d1911751313111,0xd86262e5aa49898,0x98af531562acdd09,0xc40c480ccc411a6,0x1c8e18ffa09e067e,0x1abe212d999a221a,0x1a4c6301619f6e88,0x6868c60a35eb4349,0x868c6ae42d1d2604,0xf53d87b119095ec6,0x41980681a1d81d0d,0x46019a24b403090,0x286482c8228819b8]) = true := by decide +kernel
theorem c368 : R 368 8 (p [0x222424648999909,0x1d21c323244ccc4c,0x8480921242cb490b,0x4923234989909256,0x864249590b21000a,0xacc200004438640,0x18002408049010a0,0xc0a0a0124048c855,0x10105141051602,0x2022522222222220,0x2205400000d20e46,0x37e0c6e1d434931,0x7911111156692c45,0x5888a91131316158,0x2c45488ab130122a,0x494ab71192c474ac,0x123af58ac33152a3,0x7684443568c14891,0xa8009199029a6b34,0x5b0dbb31be9eac2b,0xecc665084889a5c8,0xf48d9b1be915b633,0x6661b76661a748a6,0x6648a8881b348a68,0x626020584844cccd,0xd0d0d2619986bda,0x28ab434986930d26,0x294b43430d4a878b,0x40d81b0862a10c01]) = true := by decide +kernel
theorem c376 : R 376 8 (p [0x8909,0x6051dc2180000040,0x5814770800010160,0x51df2074e8106160,0x51dc250240000000,0x890960501d00000,0x202c0a3ae4284800,0x1d202c0a3a074e8d,0xd8101d2c0aa284a4,0x240c9dc247580800,0x10002000200222,0x270f287b21c7270,0xf266b687f29d3000,0x320000c484b0ac1,0xa01200000405814,0x45464b0e8500,0x311605f214502484,0x8536192224246489,0x99909610e3919226,0x6626025848490b2d,0x242d248c92532349,0x89909634301212c8,0x5808005056610000,0x221c7200c0012040,0x2480850605050092,0x24642a80080828a,0x828b00000008001,0x1001110138794,0x3d90e193879335b4,0x3f94e98000190000,0x6242585589c28048,0x101600500002,0x2a32424e80311605,0xf214502484853619]) = true := by decide +kernel
theorem c384 : R 384 8 (p [0x1111154,0x2022262202c42024,0xc40584440586b113,0x102c42404262c22,0x1a080180000080,0x80f5a00b1002a0,0x3d0040444441a080,0x1510a11888b8a18a,0xc43152803051048c,0x50908490d0062003,0x810000b811000010,0x111111b80b100c,0xb02019444447a888,0x88048b5100a22223,0x123d47a8f5ea33d4,0x7a88f5119ea3d446,0x7a8f592810001a08,0x88000008008,0xf501111b80b100cb,0x20191a000180001,0x8000c00007400888,0x810be935990e5,0x93699335b43f93a3,0x80000000110e5961,0x5821401541401404,0x24b302802800491,0x502cc0a01bf0202c,0xa28124242990805]) = true := by decide +kernel
theorem c392 : R 392 8 (p [0x66660912,0x3d60408f381cc838,0x24481c039044e710,0x399e60951d70277c,0xf903048800001d02,0x622024000988000e,0x90401d22a05085c3,0xdc3dc6d0b39a1847,0x52cfe86edd38100c,0x8020022070201904,0x26eb27e7263f2787,0x266f1aec64dd6888,0x8653911111112911,0x1112938200268323,0x831f87501e3070b1,0xac5f0f6680c8c8c3,0xbec935a2d8de6f51,0xd36af63342686f66,0x66440681db466684,0x462289b0d1703ae3,0x628e073e227e18ce,0x23a3a3a14f429ec6,0x3c6088e9c7474741,0x9ec83236073f86a9,0x1b1d836bb94f2d53,0xdc77a94e1e5af7b9,0x2bde5ab400000000,0x88a9605000000101,0x60563900c00c2120,0x58158e4031828100,0xac2e2c0338e58285]) = true := by decide +kernel
theorem c400 : R 400 8 (p [0x1111,0x2f2222222252222,0x2523225204004d06,0x47063f0ea04060e1,0x6358bd1110cbd9a2,0x2222205404440a88,0xc800dd60fce0c6e,0xdd61d419bc19dd8,0xc0000483d9800100,0x601000610ff9001,0x17d26b326d32fa4d,0x8ecfecfe4c568886,0x507fd129111116a2,0x2252225032205440,0x4401df09a0d1603f,0x60c6e1d420dc18d8,0xbc199802009a1898,0x9999a3ec359c359f,0xd67386c7867f862b,0x4444440286f40a88,0x151101102a0561f7,0x4440a080c25bac4b,0xf3891eb4add626ae,0xc17dd8c00300008a,0x1bc3003008881b03,0x808101d202603f4,0xb59811e743f68de,0x7fc0b159111330fb,0xb101620240499989,0x8988ab1531534340,0xf991a232370f258f,0xe2fe91c882d911ef]) = true := by decide +kernel
theorem c408 : R 408 8 (p [0x444444ccc455a491,0x1522266626222626,0x2a62ae2a847bc98a,0xbd72d10495b30888,0x889998a911522266,0x62622a4140931216,0x224a578aa11e7262,0xa415a1a249520f62,0xac551111111102a1,0x906928b51111102a,0x19044444a40a9408,0x8b56e1445ab7ca50,0x1d80c89355555414,0xce0920fac355414c,0xe55505aca5b8482c,0x81e8ec94001a0800,0x8000880800940,0x84a050040149444,0x404820200060e220,0xfad66da7f5b1e1f,0xd9fd8ac181802009,0x9981998a3ec61dc3,0x59f339c363c33fc3,0x1580000606001d22,0x4240074030300080,0x80e86061de214074,0x801e9d22a5840416,0x9df25d24816d11d6]) = true := by decide +kernel
theorem c416 : R 416 8 (p [0x188a098988181a8,0x8d9a2d9bfd98de08,0x6dad9dbaa2222222,0x3d447a1461111110,0x86d13a1111111e82,0x22d7a888f79ea3de,0x3ab790a9c2888179,0x1111112911111291,0x2902110102683238,0x31f810b87508371a,0xc5e0034100110011,0x1290100128010,0x940a0002024a8351,0xb8000e800010060,0x1017d26d32fa5,0xf499ad9fda0c98ac,0x9809a000a022049,0x1441377de6b31ace,0x7c427cd8fd0ffcc5,0x6000000005042658,0x14000028080e960,0x5007a0040581407,0x41e93d0212145c58,0x154580b403810011,0x381000101000e801,0x940a00020444404]) = true := by decide +kernel
theorem c424 : R 424 8 (p [0x800080,0x880098ec9ddc888c,0x98ec99ad9a0c9e9d,0x30110012911108,0x80008009b3c9bfc8,0x89c9f1c9aad9a7c9,0xaec0011110088800,0x9b3ca82c887c9bfc,0x9aad9a7c9aec8888,0x8999829156c9304b,0x8a9113331361511,0x313153615721262a,0x2ad8f4a9a2049256,0xcc22242444ccc54b,0x888c88999898096,0x11526242d24892a1,0x1a849890b012c686,0x24958ab010000c0,0x22223200c0012,0x4443e4042830000,0x490120ac0c020c20,0xa28203258c044004,0x580000c458854444,0x3ec4c485444c0444,0x48000850444500c0,0x48d0c05b4b37fb31,0xfb349f355b35db75]) = true := by decide +kernel
theorem c432 : R 432 8 (p [0x888899511111e85,0x184444444433d088,0xf511101111ea3d7a,0x8b5ea73d47bcb56a,0x222222654447a146,0x1111111108cfa111,0xea22202223d47af5,0x39ea3d47af792a92,0x2206c02240422240,0x426206c42a22204,0x442222226660a4,0x55b24c12c22a444c,0xcc4d85444c4c54d8,0x55c8498a8ab63d2a,0x689302492b661111,0x11333152c22a444c,0xcc4c04b0ac122626,0x224a57909311523a,0x55a2249522f62ac0,0x6aaaaa8285c1245f,0x586aa8285caaa0b5,0x94b7cd65613b2511,0x11111111e8518444,0x4444433d088f5111,0x1116bd67b4e7a8f,0x516bd4e7a8f796ad,0x400c004400442200,0x220026cf26ff222b,0x27c726ab669f26bb]) = true := by decide +kernel
theorem c440 : R 440 8 (p [0x1c4340c74,0x44709820e1bc1c41,0xdddca438bbbbb948,0x772d88531101c24,0x86c7474724192634,0x8331c2580a221921,0x201a113a06859c61,0xb08090c08888089c,0x346f07620da44004,0x44884680ec688531,0x10c8091ca623897e,0x2388a45434024222,0x4002222002222222,0x2222223d0a2c8b51,0x96d111102c323d4,0x7a8f5ea43d47a88f,0x5106bd4432f521ea,0x3d832662206859c2,0x257e253824fe4041,0xa90f506925c07620,0xda487a37b8384a22,0x2022223d0044401b,0xd035495902c48e83,0x60810681109241a8,0x3786921c022270d2,0x24041a35ec59db10,0x342ce111fc11d91b,0x810d487bc346c240,0xdec4440444400444]) = true := by decide +kernel
theorem c448 : R 448 8 (p [0x297e1bc,0x3786f1d1a07848de,0x6367a88db3678681,0xb3836cb11a3688d4,0xb4468d2a37288d1a,0xc46a5a2346811ad6,0x88d1ac46a54a358b,0x12a7e82a329f29b0,0x297c288ee426b267,0x42630a904b649e4,0x8e08477434a4e0a3,0xf8a2c69438d28382,0x7f0ec21a4f688808,0x888008891101d85d,0x1d1d01d891510808,0x8088880888800889,0x1101d84363a1396c,0x71d48a864046048,0x4832090880088911,0x1c2486c74272d80,0xec48a824832089c0,0x90888088900d089d,0xd1ca4868168e5a4c,0x8346902227710222,0x2dee22404ee5b108,0xd04ee1d8504e64df,0x11ca62394c176240,0x526b88e5a4901511,0x80121086d1911120,0x111111111111100,0xeb2194432b510cad,0x6434832865099d11,0x110cc19432881510,0x8dd10cc21908233]) = true := by decide +kernel
theorem c456 : R 456 8 (p [0x774729e01b9,0x5a71cb406e440d1,0xa09ddc9c09dddddc,0xa6202a7077224440,0x709282cf2cb88e53,0x11ca623b121202b0,0x1444324240342223,0x41639715688e8e52,0x91ca60204961c72d,0x4880812c8c455f10,0x2d6910102610cc14,0x4005a3415fc37456,0x88866868e2bb4888,0xe82842352069440e,0x7a44434218802dd0,0x3548d0b38c56e361,0x106b0460d1bc349,0xd06a42270d1bc34,0x6d2200222459db10,0x8435c5c6cd82b342,0x2af1a508468dae1a,0x36086a45420d0a84,0x4c3529888aae3a3a,0x3a03b1202c444076,0x1202405404444044,0x4400444881b1cf63,0x9ec70163060094dc,0x74747413bf158023,0x61ef0d1b1c046e77,0x3de52f7b88f1d7bc,0xa5ef715e4af794a9]) = true := by decide +kernel
theorem c464 : R 464 8 (p [0x4e2402442e22,0x220269ad4d6cc7ed,0xd46925b51fb443a0,0x30d7971bd05c601c,0x43606c15b2490043,0x2351210068906681,0xb127868640d2ce0a,0x66423468de6528cc,0xcc448d0cdf6cd1f6,0x1ace19cc6d9bc341,0xc319c7d460244868,0x9ad16c7fd491dab,0xd8cd8dd0a1bee211,0x912200a4143425,0x31174de68b1ac7fc,0x5bfc487d13fcc671,0x36394c7298e52c6,0x96dc747474163f7,0xd802360aff868d8e,0x2235c5fb94f2953d,0xc4794a9e52a7b94f,0x1153ca5496bf0de1,0xb9c246f0de2a3798,0xd9e8b673b06d9b3c,0x36cb11a958b0f8dc,0x1a3628d93b468d1a,0xc46b14bc46a9e52a,0x5c0c6c98a3468d62,0x358b1fbc5b65ae5a,0x6587027056e56703,0x606c70d16f21d322]) = true := by decide +kernel
theorem c472 : R 472 8 (p [0x988a180b0a009113,0x11d064a2269acd1,0x6c5ded14704b6d13,0xecc664505f711104,0xcc45103b65050d11,0xd379a2c6b1ff15df,0x17bf44ff319b3334,0x4179c343498662ef,0x6e88686030d246d3,0x43498664327875ce,0xc16893cf608c9688,0x9324bae24c492666,0x62826866fb66668f,0xb0d670ce636cde3e,0xc341c31993211401,0x424d68b63fea56ec,0x6ed5ec664880c85c,0xc4881365fe6b1bf5,0x2576af63342e6fbe,0x84282e72802889c1,0x5089b929888e8d9b,0x3591c6b1b8dea349,0x4c6b578d63382402,0x446264406f78ab2e,0x36f775724f70b7f3]) = true := by decide +kernel
theorem c480 : R 480 8 (p [0x20909119098926b,0x45c79cdea4e6d5ec,0x6708500613a90190,0x9a200a1434253117,0x4de6ff9ac6fdd789,0xbf9abf98cc8c1d82,0x909388891b3e5ed,0x8ddbffa935d5183b,0xb333334341168226,0x6d0c4ccd1f62a3e,0x2a3feb39c363c163,0xc341818180024501,0x900c2002405a2e6,0x534a5ec98dc9bf,0xcba9619339357a44,0x220124221441174d,0xe6471ac7fd04fc4b,0xfd49fcc66d011cf2,0xfdd1dd0005d1d427,0xd0c01c3783848767,0x3347777064716771,0x166eee2ffeee52cc,0xccc4d05f6ccd10cc,0xd0decd1f61ace0bc,0xc6fd82bf88e78633]) = true := by decide +kernel
theorem c488 : R 488 8 (p [0xe,0xe844e5a09d4040c7,0x513a8086cd9ad163,0x4c4c6b1b8dea34a1,0xc6b19b0220212187,0xcd68b6336379bd4a,0xdabd98121801228,0x8101981a26c37fc,0x319cd6378eb04ff0,0xd5f110616d0cc511,0x110cd10443bef4db,0xfd6d3e6c7efbcd07,0xcc67c61709110891,0x358dd91fa969cd6a,0xf633824244642249,0xad171e737a967b57,0xb19c2140184ea406,0x428802850d094c45,0xd379bfe6b1bf75e2,0xcbe6afe633660460,0x60848321024c1d21,0x8181a3ec359c359f,0xd67386c782778683]) = true := by decide +kernel
theorem c496 : R 496 8 (p [0x8242464244,0x9ad16c6f37a955b5,0x7b199201232118fb,0x224d68b6379bd4a8,0xdeed8cd0a00c2752,0x121524224054226,0x84a622e713e8239a,0xc6fdd78a7f9eef98,0xce0c2cc0d9998b98,0x9ecfeb59b69fd6c7,0x2db6836338203072,0x602e620fad66da7,0xf5b1ca6da0d8ad90,0x9110c6c926b45f5,0x6379a52713ec66cc,0xc804901489919928,0x8a26c345c751ac6f,0x51f113f0c6663e8,0x8808636861e935a2,0xcc5d8de6f528b633]) = true := by decide +kernel
theorem c504 : R 504 8 (p [0x440,0x61af2e37a0d6f8d5,0xd003886c0d8ff1ac,0x92406b1f82191a8f,0x46b0d63f401a2419,0xa06c49e1a19034b3,0x814b321e1a3668de,0x65311d1d1d1cb614,0xf1d6306009a9c747,0x47419e3b0146c1a3,0xf0d1b1c246bdee53,0xcb54f709e5aa796a,0x9ee3bc454f2d5bc6,0xa61c89066e90378d,0x3e006a2202044071,0xd61b09cb4122a120,0xc823741938224190,0x48a4888448880e12,0x46971d1d09cb603b,0x122bb920c8240560,0x484832090900d088,0x8d068f01d8d10d0c,0x809111c687091511,0x90f41120c804254,0x48044488e81a1670,0x8cff8cee0cde3901,0x6a43d1bca46a0d3,0x3380ec41b43521e8,0xde1a378394a0da44,0x4044447a0088911d,0x1d1d1d0a7b18b13c,0x132f32b8e8e8327,0xe833d90146c3de52,0x346991c7291b5dcf,0x796bdee13d4f796b,0xd643eece4af796ad]) = true := by decide +kernel
theorem c512 : R 512 8 (p [0x4e2402442e222,0x269ad4d6cc7edd46,0x999b527b443a2030,0xd7971bd06de801c4,0x3606c158d6492037,0x10c8d41a3521006,0x8906681b12786864,0xd2ce0a6643c3468,0xde65244450049809,0x13e7941313173301,0x26288886622c7645,0xc6de5d9cd4b63916,0x83236970488c0488,0xc85cc881a5c8cd6f,0x4f532f70b84b36b4,0x287cf828029c6c69,0x105cb59098d9d202,0xa11342531109ed3c,0x6afa591fbaf195f3,0x85f425b372450109,0x64460a0808d4051a,0x6219e2f9f98fe3ac,0x193c425a22205e44,0x363444444444a464,0x4a40800d20c8e0c7,0xe1d40d7c1c2c6c71,0xa71212d002442e22,0x222212da5991d98f,0xdba8d3236a4f684b]) = true := by decide +kernel
theorem c520 : R 520 8 (p [0x118999901,0xa0e3d99a11990293,0x4375c3f3c1c18d6e,0xb8347883f8633862,0x838f886824862803,0x50d1d37a1ac6b1,0xff1c5f41ff457f31,0x9a22222222221948,0x809a10d60c7e0686,0x149e115fd68611c7,0xf11c707dc011d0d,0xc01ddcdd246f701d,0x2e2ce8e23dc6ff11,0xdd27ba09102190b9,0x8911026cbfcd637e,0xa67ed5ec666f685c,0xdf7d108506ee5005,0x3a9239382a113725,0x3111d1b366b238d6,0x371bd4699d8d6af1,0xac670480488c85d0,0x881a5c8cdbf4f533,0x770b84b44440bc88,0x88888948888948c8,0x948100134191c18f,0xc3a81b983858d62f]) = true := by decide +kernel
theorem c528 : R 528 8 (p [0x2,0xd00002e39f2c39b8,0x20140e5c00000e4c,0x80b002803d0a021a,0xf4b12850050d7a04,0x270289e8d2c0aa1b,0x80b4000000009889,0x900a0000004c424,0x28000258327401e,0xa500202120b4a084,0x82d832662189b989,0x8eddddb4d8edb1da,0xd8ed8ce09019190,0xb9911badf9d8ddba,0xfa9a9b49b19c1720,0x4321713222206972,0x3d2c6fd4d3da4d8c,0xd9b9a19899a18ee2,0x4ee18ef99ce1b1e1,0x8ee18ce09009190b,0x9126b45b1bcdea69,0x6d5ec66cccc4ccd0,0xcccccd1f6250e0e1,0xc6fd88e7892b8633]) = true := by decide +kernel
theorem c536 : R 536 8 (p [0x21a40477,0xe4c0408880811208,0x9848221011d39002,0x1205020460005a89,0xc888888881511110,0x2a72219408006eb0,0x7e7063f0ea075e13,0x9635d8c880b8091d,0xb81410071d22e0ec,0x26e812c50437efd6,0xb31ace635b1c69cf,0x8d6831ac56887768,0x76e8888888881500,0x9129191000348391,0x831f8750397070b0,0x9762f4484444a044,0x444444209a10ce0d,0x160c7e1d40e4f98b,0xd11102f222222225,0x22223225204004d0,0x68b063f03b303a70,0xa3b1ac5e88886539,0x1111111291111129,0x38200268323831f8,0x7503a3070b1ac5e0,0x75e3408ead000,0x100000d7c000a4,0xa0001d380d021280,0x7460434810028d4]) = true := by decide +kernel
theorem c544 : R 544 8 (p [0x278000011,0x19016912171201,0xb196929cf2ea4d26,0x5a46c71931b92210,0x51a4047488908091,0x8281031301002c4,0x1a481408ecc10801,0xea22222220137da0,0x5444440444440443,0x29080c25bac4bf38,0x963f3b1ee260fc27,0xdd8c008a1bee1888,0x820ec0111477de,0x9431ace7c78fd1cf,0xd257cc5600000014,0x14763dca0f1c800e,0x8000901214404018,0x141477090105115,0xe20a3be482f16f85,0x5167222205e44444,0x4440a88888153910,0xca04003758323831,0xf87503c306931aec,0x6800078634092a00,0x2000001afa002,0xd02c42040a21a,0x8140888881539111,0x1111291111291912,0x9020024bc208c18f,0xc3a81df84e58d62f]) = true := by decide +kernel
theorem c552 : R 552 8 (p [0x240,0x188a9009000022,0xa200a00c441425c9,0x410192ba4ace7c9e,0xa55a7e4b17953db0,0x320000c484b0a,0xb1385009127b6000,0x40580140004811,0x519212740188b02f,0x90a28212065b0c91,0x12123244ccc848e9,0x1eb953cf23244ccc,0x4c8480a196b24248,0x610ad643242d248c,0x8d262642495a190c,0x49435590b210c0c0,0xa0acc20000447ae4,0x181802404901012,0x4042b2e860505009,0x2024642a80080828,0xa082a8b0330f4f30,0x4890254f3c0e6609,0x1204f2f2ee14b807,0xe792aa409dc384,0xf13a88865111111,0x1010100eec1c,0x4c281c3a83dd8389,0x8317931ba333441d,0xbb1dbbbb39b63b41,0xb1db15b1ba2205e4,0x4444444a4444a440,0x444a0800d20c8e0c,0x7e1d43483498d62f]) = true := by decide +kernel
theorem c560 : R 560 8 (p [0x141400004cf2e,0x42402809127d6140,0x4042402898ff0,0x4a14026b080922a0,0x6400809282d28212,0x644dd24a0646a11,0x330d7971b07e7c7c,0xe9ccc3606cb58d24,0x42351e8d1a844c35,0x90f370d1bf5868d1,0xbf46f00220500009,0x3f3000003a002400,0x4901202d004a4004,0xa094002491100089,0x90288d6d0028001,0xf7800000901294fa,0xcb8f9c8000e801d0,0x120248f8c16d0661,0x2102020f4908d207,0xa958dc808d35707a,0x959ec92800000001,0x222000020022,0x20263b277723d726,0x3b26c76683278f44,0x4444007cf44a4a4a,0x12888880088080d,0x8e2787a794af9d44,0xbdd855bb18090007,0xcf00220012c24049,0x1500022208020262,0xac7654f3d8eddfca,0xb63916832af1e800,0xf9e0008151110800,0xa8808b491ef91e,0x5937f97569472967]) = true := by decide +kernel
theorem c568 : R 568 8 (p [0x41311037,0x1131dbbb9f9b1db6,0x3b41b1dbc7a2205a,0x1744a44044444400,0x36b071303ef0a57,0xea0f760e26166ec,0x6888815111009f3d,0x10ca0540a0251111,0x91010184e9127d,0x62591cef512d2615,0xf177142e00450f9e,0x102623998880088a,0x398ef8f9d8eddff9,0xb1f9a0f98ef9e3e8,0x5c9111081388d9f4,0x9fd9f1b7ff5693d3,0x2ce00dc04ccc04d0,0xc7718df0c77cce70,0xd8f0c770f1e00002,0x7800001100190169,0x121272d2403632d2,0x539e5d49a4cb48d8,0xe323f74000123409,0x2a001fb800020022,0x30125420407a,0x4c3612c08ea01904]) = true := by decide +kernel
theorem c576 : R 576 8 (p [0x8000246812540000,0x400000128800800,0xc0495081028986c4,0x3811d40a04000a0a,0x267972120140,0x48500001010900a2,0x6d8c0e85009a0124,0x540c805a002024a0,0x14a084819124940c,0x8d422661af2e3610,0xd39986c0d96b1a4,0x8846a3d1a351690d,0x42352108986b21e6,0xe1a352b0d1a3408d,0xe440a00012806000,0x24010168025200,0x2504a00124888004,0x48481446de801400,0x800100001001,0x110131d93bb91ff9,0x31d9363b34193c78,0x1900006242585,0x608500900000202c,0xa000022a3258742,0x80188b02f90a2821,0x214d864889091922,0x666425847fe46489,0x9989809621824849,0xc3d5a485a491924,0xa6469313212c6860,0x3025eb2160200141,0x5984000088ffc803,0x48100920ac721,0x81414024809190aa,0x2020a2820aa2c0]) = true := by decide +kernel
theorem c584 : R 584 8 (p [0x844cc35e,0x5c6c205f330d81b2,0xd648846a410d4290,0x844c3590f30d1a95,0x868d1a846f205000,0x940b00000120080,0xb4129000004a2200,0x11212051171a0050,0x8202086e220063b7,0x7763b6d36c768363,0xb62b4440b3368888,0x8894888894088000,0x6f60e2614ae0c6e1,0xd41eec1c4c2edd8d,0x102a222220137da2,0x544440244328814,0x4a220203096eb12,0xc8e258dd2f512d26,0x16eec7337c0045cd,0xf711044102420820,0x4f0011170d63b63b,0x77f1ada635b1c6b4,0x18d63b1ac5733648,0x8885c40086efa501,0xdbfd8dfab49e96bb,0x82206e2263b77740,0x363b6c768363b78f]) = true := by decide +kernel
theorem c592 : R 592 8 (p [0xaaaaaa0a6507f,0xea0dd20bd552d32,0x84cd505af3947504,0xd29d37f2eb20206e,0x220063b77763b6d3,0x6c768363b62b4444,0x4444026fb4444440,0x24432880888080c2,0x5bac4b23896374bd,0x44b4985fbb180117,0x37dc4110409020e3,0xa00445c358ed8edd,0xfc6c658d6c71ad06,0x358ec6b159222217,0x100173e940f6ff63,0x7ead27a5aee08818,0x9c3e1ed02dc3e11d,0x9fdc3ddad000048d,0x24a800000800000,0x2510010018092a11,0x205130d887023a8,0x14080001400004cf,0x2e42402809000002,0x2120144db180500,0x9a02032016800809,0x282d280322492819]) = true := by decide +kernel
theorem c600 : R 600 8 (p [0x22222521,0x94440a8656a1b842,0x19a2d445a86510ca,0x543208949494881,0x5296f9044aa04a8b,0x40ef06717f800300,0x40001001d622292,0xb29432423292b28e,0x7892b2baf4888688,0x844888488838fe6e,0xbe86b1ac7fd07fd2,0x3fc18fc85e508444,0x5c445080cc08d0c0,0x5a2bda1ad98fda0f,0xf9aad830d90ac888,0x889a10bd8292168a,0x4485644407a18988,0x909312162a62a692,0x4c4950a13b75a1c9,0xe7a495b30000000a,0xe1c800e8000903a,0x4040740e81d0a03,0xa400f4e915e205a7,0x507cb8e0c169d23b,0xc44444849a0e1d90,0x9121191101e86262,0x4248490f19242c44,0x950b492624a8506d,0xba4f257ac8580003,0xe9121190060,0x60250203a4180199,0xc400e91056115220,0xac4172e2ef0aa2c6]) = true := by decide +kernel
theorem c608 : R 608 8 (p [0x10140120,0x268200802686280e,0x63be77f1ace7cd8f,0xcc77cd07cc564d04,0x1c460ec7780eda6,0xc76d8ed06c76e8e9,0xc88b5111101102a2,0x1072d0d21416087e,0x19461d420dc6cb98,0x330090626060626,0x863b8beb8befebd7,0x86c7863b8abf8480,0x2803100880909009,0x14239baf991c6b1,0xff47bf349f065f21,0xd9434721da700d4b,0x1dd10d008444c5c8,0x5010899383909838,0x92b77319871de24a,0x74000a1e5,0xc8480503a0074000,0x80848053b87e1424,0xe9003d3a07408,0xe805a2e2120b4ea,0x1b91de22504d1cf2,0xfd1dd10d1d1d8d7d,0x45cc5c846f11377,0x73777219b77749ee]) = true := by decide +kernel
theorem c616 : R 616 8 (p [0x444444d0c,0x1484954576c9304b,0x914c889a1829196,0xc2a226260a54d855,0xc4c14a9b0ab82f29,0xe3bc958285444444,0x86444f4444406444,0x4044484883bf4ed4,0x7fd6733acd67512d,0x4b41a22252222227,0x80225205404a44a4,0x4005a88485193718,0xdf191f3aa23a2195,0x69f0000000a01275,0x12ca0b10f1032088,0xe00014064a0b00c8,0x50510160505057,0x160572de53c5794,0xd5555505339c44d2,0x21d550533866a82d,0x652daca3aa608801,0xb8898eddddb4d8ed,0xb1da0d8ed8ac0180,0x99818a18ee24ee1,0x8ef99ce1b1e18ee1,0x8ac00a18a00020e8,0x110731df3bf8d673,0xe6c7e93be63be62b]) = true := by decide +kernel
theorem c624 : R 624 8 (p [0x1cc0c0448908bec,0xc835018cc099b88f,0xd4b10cc80845cc,0x5c45001388981096,0xb071256ee6330813,0xcc45111102c22202,0x222223225204004d,0x647063f0ea08b60,0xe17cc5e000000007,0x588a921000000022,0xa3a46428000801d2,0x22c022a44145c548,0x29b16b0131dc9db1,0xdb69b1db63b1db15,0x9111101317016003,0x7db7d66d36faccd7,0xcd06df598ad11111,0x102a198646fb4444,0x4064444044484883,0xbf4eb59fd6733acd,0x67515d4b41800203,0x7d80200162007022,0x22041367931b932,0x39752453e69f20d7]) = true := by decide +kernel
theorem c632 : R 632 8 (p [0x88f6888888,0x651111281101100c,0x6c348391875046f0,0x6370d21c6c5e0008,0xee08e60008140806,0x40310080b00011bd,0x280918d00c91218,0xba21007434700010,0x31d2e2e1ac76c76e,0xee351ac6c658d6c7,0x1ac76358ac000000,0x129723590000005,0x1021f9019a00cae,0x21409480b00a4810,0x10a21a6261543508,0x41774373131dbbbb,0x1db69b63b41b1db1,0x581101202c22e620,0x203bc0c444c44ccc,0x76ceeecc76cda74d,0xed8ecd06cc564400,0xc8ce44c76eeeda6c,0x76d8ed06c76c568c,0xe9c80888061fa5c8,0xd18d17d8dfae9973]) = true := by decide +kernel
theorem c640 : R 640 8 (p [0x8,0x34100128000200,0x220202000610d02c,0x405a88808004cc00,0x4cc0c50c7712770e,0xffcce70d8f0c770c,0x56004cc440c0404c,0x4d1f6250e11fc6b3,0x9c473c495c315c11,0x431131dbbbb69b39,0xb63b41b1db15b102,0x3d931dbbbb63b69b,0x1dc73b1db1580331,0x10001031313431dc,0x4a1c3638d6d388e7,0x863b862b44467444,0x4445a88888089488,0x63e1a4208c11dc,0x18dc3a8690e762f4,0x67e047b263b77747,0x36d363b6c763b62b]) = true := by decide +kernel
theorem c648 : R 648 8 (p [0x32001404d24b,0x280900000c202c,0xa001404c64b028,0x200848513d80aa8,0x4206400000682000,0x200002002002,0x5080021281401000,0x4250291101000004,0x800013492c00a024,0x3080b0028005,0x13092c0a0b97080,0x212144f602aa300c,0xa222222201014445,0xa88814111111900c,0x90611d7133b40ee2,0x6eae7521ceb89917,0xf3260205d0500c40,0x40450e1f10f70ce6,0xe1f08f09070cff0e,0xd6405c0480a08038,0xe913431410d63b63,0xb77f1ace635b1c6b,0x1d8d6831ac56cccc,0x661a1eb421602c90,0x6c35a18ac3401603,0xd065a18cc0164a3,0x5a06c491a761ec40,0x9330860880001912,0x90e00004c9064009,0x400e805201240144,0xdd00000a4c648028,0x4010510580aa8c0]) = true := by decide +kernel
theorem c656 : R 656 8 (p [0x11,0x11113330522ad926,0x9611522266626c2,0xa226262a6c2ae2a8,0x528c98a8ab157ad1,0x2492b66111113d2,0xad0c54b08a91152,0xad0c4c54b08293d,0x62626024978aa4fa,0x4b93d67a455b98af,0x492a91ec558a8000,0x60090a0a3b1ee50,0x93e4007403004809,0xa20200c0c0a0a3b,0x848081e915e18f20,0x21477c905e2df0aa,0x23bd9998244a4d81,0x292e07320e09120,0x700e09ce20700e79,0x2a92677cf903048d,0x55555050b82523eb,0xd55050b955416b2,0x96e1f256b09d9208,0x8003410010000111,0x1000e825022,0x221701620192040,0x3203511139111111,0x1111110820026834,0x5831f824585cb851,0xd8d62f044001a080,0x800008880000080,0x766094009168805,0xc05880648100c80d]) = true := by decide +kernel
theorem c664 : R 664 8 (p [0x4,0x44404892cd9a4b01,0x2c03058880911313,0x12c622292d8058b,0x186b0124af2c0ac0,0x60848967b0000c00,0x22425815984300,0x80b0280000ab,0x331831a0b00ca22,0x2222054026fb40a8,0x8888088888088652,0x10184b75897e712c,0x7e763dc4c1f881bb,0x180311437dc03110,0x1041d0022828ef,0xbd286359cf927fa3,0x9fa8df98ad111110,0x1a1bd0ca22220222,0x5443209094e8107,0x5bacebf3a563f3a9,0x3676aec3fdd8c000,0x48134378090002,0x62000c203a404040,0xa0afd2ad66859cca,0xa4bd1bcff9562b46,0x886f888440644888,0x17b488a22e9bcd16,0x358ff924f92afa27,0xf98cc88899929d82,0x9016202404999898,0x988ab15315345340,0xbd916cf22d17258f,0xe2fe91c887d914a3]) = true := by decide +kernel
theorem c672 : R 672 8 (p [0x30000089,0x96056610c000002,0x2c0a00002ac0c06,0xc2c0acc2d058065,0x38100c8020022070,0x20190426eb27e726,0x3f2787266f1aec64,0xdd60001800004484,0xb02b308600000101,0x6050000156060306,0x1605661682c03244,0x444f482b43152c22,0xa445482b4313152c,0x20a4f5898980925e,0x3c727acf48a96056,0xe62bd24aa5db1562,0xb555554142e094bb,0xac3554142e55505a,0xca5be68ad613b243,0x8100c80200207021,0x37593f3931f92599,0x55d8d76326eb4444,0x329c888888894889,0xc1001341a2c18fc1,0x2bc12dc28ec6b179,0x11221051a4047488,0x8908089108281030,0xd260204916c05883,0x4902811d9821003d]) = true := by decide +kernel
theorem c680 : R 680 8 (p [0xcc4,0xd70000224d32c0a0,0xc001204180141404,0x499e154004058145,0x670b00ca222194,0x4446244cb2a98e88,0x88888c8510a215a8,0x886590a194428888,0x590a214484af5992,0x92912911111132c1,0x12929292902a5101,0x4a44a4a444a24a44,0x4424440aa24aaaaa,0xa0ab531f2aaaa82d,0x1ae3541680d057a,0x770e102f48888c91,0x33125f9113331301,0x2c4304898988c925,0x32349899091d6889,0x2840000ce2618000,0x1125f90606000902,0x2c20ac7200004464,0x2b00080828a00ce0,0x1210016113cb8000,0x3116313121520212,0x3101356b90361033,0x4946020200a44cc0,0xd840348690023305]) = true := by decide +kernel
theorem c688 : R 688 8 (p [0x9000000,0x264e720000012018,0x4c01680004810100,0x52e00b44c9c60173,0x9090402220224e3,0x66220212804741,0x1101000080208b00,0xcb0211109222420,0x22a7722286264205,0x8449bec4c4058888,0x8084008440001598,0x400008a9dcb02830,0x80b02b1c805,0x5011190aa00602c,0xa280aa679703200,0x180000449be4018,0x740b0300000882,0xa80180828a00c996,0xc02222220224db22,0x26662224d3222666,0x2260284840840c44,0x4000159840000893,0x6c80300048106105,0x63900a0a02232154,0x40414501545804,0x4445489999096126,0x9911333111218432,0x4989092542349899,0x91d688928590b01]) = true := by decide +kernel
theorem c696 : R 696 8 (p [0x846400188b00,0x88908c9133133113,0x1016222020021111,0x1194f38c3226664f,0x7224ef264e76624d,0xf62c4d382448596b,0x31192c5f67340b26,0x2623ad1024cb25fb,0x11279a21192002c,0x262202c000622c02,0x4462602004224444,0x326630d111110c82,0x25222222194624cf,0x44a4a4632948888c,0x489024cb19432844,0x40449de444047508,0x910a220210333113,0x1023a0844018000,0x449de40019401,0x95e400882a800808,0x2804810275905679,0x21a1545808004080,0x9d6000081400948,0x8888800000588140,0x8488448c4c4cc9c,0xec4c4c4511191692,0x1231311231110966]) = true := by decide +kernel
theorem c704 : R 704 8 (p [0x8844f2e440449,0xf64044051fe04250,0x88988a0010005206,0x22a444040002b308,0x113cb90506000,0x1010563900a0a0,0x2232154004041450,0x1545804444648998,0x93dc889998980962,0x1824504c46492991,0xa4c4c848eb444942,0xc858080060500001,0x13cb960506060000,0x1016056390c0c0aa,0xc22a0642a80080b,0x28a02a8b00c9111,0x13cb901113110161,0x1231310111333101,0x4b59002110113cba,0x2110001111016106,0x2019000622c00a22,0x442264042004222c,0x224f3200c0,0x1204184158e4302,0x8280490123215800,0x4041450154581555,0x554b4cc6181aaaaa,0xa640e26bd505c03,0x81569dc3840a61ad]) = true := by decide +kernel
theorem c712 : R 712 8 (p [0x2000,0x287a00222110100,0x169291b250b26ff2,0xa03669f296722222,0x2022503222666226,0x2050c6449b6444c,0xcc405848c4044008,0x440484400580449f,0xec4c40584180000c,0x4580144888084008,0x4458444454899990,0x9612819113331143,0x1a18244560cc9262,0x4249508d26264249,0x5a20499642c04088,0x880830000188b002,0x8893fd8980b09188,0x8801088b0003028,0x89e5cb028331,0x41c30000080b02b3,0x1fc30308a8190020,0x2c0a28033974b00c,0x91113cb901128191,0x3110143191311310,0x14b5903115220000,0xcc50700002250320,0xc00120449fe158e,0x40300481127d8567,0x9002020a280aa2c0]) = true := by decide +kernel
theorem c720 : R 720 8 (p [0x115222226260,0x258c44444cd87580,0xa12c622a450cc04c,0xb3b9631371562a58,0xc50056c321000032,0x2545c00018944c8a,0x8021003a040248a8,0x500001151923a014,0x188828514510536,0x19400202c4004200,0x800880080588004,0x4058814008088888,0x151111ea0532cee9,0x4088151111102a53,0x22222190a814ca50,0x222050c4a6404b40,0xc000000044400040,0x4e1e50f64e1e4996,0x508eccfe4ed60000,0x44024000888000,0x820080990b87b87d,0x43a14c74308f259f,0xd0bb580000010100,0x100131d93bb946,0x5931d931db34193c,0x7800000110090612,0x400044410240804,0x931563b2b196c76e,0xfe558ec8b419578f]) = true := by decide +kernel
theorem c728 : R 728 8 (p [0x24000,0x1890961582140240,0x89096005002a,0x7408a8496150a00,0x622c0be428a00909,0xa6c328888888864,0x90ca222221022021,0x904a003275c4ce,0xd03b89bab9dc533a,0xc5e5545d08c93101,0x220101402c46670f,0x687b6673666b887f,0x610b651344440a88,0x88f502a505720881,0x51111102a5322222,0x190a815282e10444,0xa8152991e841649,0xf200006400018909,0x92b040480000101,0x60050000224a64b0,0xe850031160592f0a,0x281242429909922a,0x44444c4c04b18888,0x899b0eb012c2ac4e,0xc4548a1980961582,0xc4dc558a91d62864,0x24244b9000012000,0xc484b0ac10a0120,0x405814000045,0x424b0a8502106224,0x217c940921214d86,0x48888c91333218ac,0x4e4a26444ccc4c04,0xb089898929960274,0x928d2624ac85eb1d,0x96340982242590a1]) = true := by decide +kernel
theorem c736 : R 736 8 (p [0x444c4040c,0xe1ec9ced50ed08f0,0xcfece1eced600081,0x40540488804dee49,0xc6521e4eae4a4714,0x8656ee4444004404,0x88948c9101089182,0x9030942a2262042a,0x40440044000000c0,0x3a04018000c440,0x405f49acc947c9b,0x4c99ada1fc9d1c00,0x2800008947cb028,0x48951b000000a46,0x40b0282805050115,0x1605500301605141,0x90a6c00a0000741,0x8089c3caf4c937c9,0xc3c99ad99fcaadd1,0x1129111000ea2220,0x222200221203637,0xbe28de4afe3ab896,0x9f42c5e001800000,0x1844405f4a7cc99c,0xc99acbe8d683262b]) = true := by decide +kernel
theorem c744 : R 744 8 (p [0x2002002220270f,0x287b24f3270f2847,0x667f276b2222240d,0x80444c840d8848c6,0x410a889991880810,0x191001f3c1002801,0x52022137b927d94a,0xf945993abb4a3935,0xd800000006000061,0x1017d2fa4da64cd,0x65f46b4193158000,0x100001d20270f24,0xef2a872847270fe6,0x7f276b4044128488,0x88800dee09d6121e,0xa4e0eae128e5116,0x8889408825111129,0x1111291001026832,0x3831f8295875069f,0x262f00020400c000,0x527404006202c40a,0x202c440420444]) = true := by decide +kernel
theorem c752 : R 752 8 (p [0x600000,0x6111017d2fa4da,0x64cd65f46b419315,0xa006002000220022,0x210714d264726372,0x5372ea35a7ca52c8,0x8888999880b61610,0x12226632c14c9160,0x52250b62626c2a02,0xe503c989b0a9a204,0xc4960a14888881b0,0x880911202112319,0x206c42a222646206,0x4204064400024004,0x408809c3ca1e,0xc94cc99cca11d99f,0xc9dad1111111001f,0x3d12804a22220022,0x2036389e283e64b,0xe3ab897131137f30,0x7cf02020020270,0xf2503270f270f284,0x7667f276b0004a44,0x2a26f7252f24ff,0x295f2757694726bb]) = true := by decide +kernel
theorem c760 : R 760 8 (p [0x3,0x3334445315868692,0xca7edd114c161a1a,0x1a29aa1a1b9ea167,0xb6ae4ad1d2604892,0x222226622a444ccc,0x4c04b0ac12262622,0x4a57909311523a55,0xa180c492aa775555,0x54142e0953bac355,0x4142e55505aca5be,0x6b2b09d92444444c,0xcc1484b611522a44,0x4ccc14a988928126,0x242d854c55c849b0,0xa92b1515c2c7624b,0x1d822223284899a4,0xb218a4a66444ccc4,0xc04b08a0988cb013,0xa49469313212c688,0x2242590b01000020,0x40040404e1e50f,0x649b64e1e508eccf,0xe4ed644440044048,0x894bd11011089182,0x9036215113102150,0x2032211110011231,0x9206c42a2252f444,0x42262042a040644]) = true := by decide +kernel
theorem c768 : R 768 8 (p [0x155555,0x4142e09567ac3554,0x142e55505aca5be6,0xb2b09d9214141414,0x14144b48a8090120,0x740e81d0124548a9,0x92a024000888000,0x80820e8100926122,0x529d3a2509555f55,0x312744aa5952a252,0x8942950a543341b3,0xa54e907a19288949,0x494954ac6888800a,0xbe95494881501292,0x92902a5062525252,0x540a180ab694809,0x40d5554aaf54142e,0x9553af341551c2e,0x561aa0a17153d6a0,0xbd65613aa7e88888,0x888815280952d028,0x554744440b408888,0x8815281129102a50,0x205080c254300000,0x222a58159e430,0xab0000080b0,0x2810810616056616,0x82c0320000000044,0x84b028ee103a0000,0xc05814770800030,0x16051df2074ea098,0x101d2c0a3b860489]) = true := by decide +kernel
theorem c776 : R 776 8 (p [0x44,0x4044b06004440425,0x8008080080b0102,0x8b008491412b591,0x222222252522002b,0xfa552bda22252553,0x9440b40888815291,0x1102a5252025205,0x40a6708600908222,0x2226662a58454889,0x9988828126242c44,0x94af212622a5815a,0x180c492aacec5580,0xb333444256030858,0xab2bbb744096030a,0xe6c561a1a00b2584,0x2c961b94a56ce433,0x4a836c763a4c2182,0x308624a222194444,0x40a814195dd1ea22,0xd40a8156ab7a0504,0x5a88881502a05064,0xa4a45b482e9408b4,0xec0640cda222222,0x22054a0257340a15,0x5bd111102d022222,0x2054a044a440a940,0x814203095ac00000,0x89096051d7207,0x40000180b028eb90,0x602c0a3a074ea,0x98101d2c0a3a502,0x4490903277091111,0x1333152124548899,0x9898a9092aace4f4,0x931216224a57909,0x311523af5a18ab15]) = true := by decide +kernel
theorem c784 : R 784 8 (p [0x89e5c880008880,0xb0830000188b00b1,0x8898a8111021312,0xad91162225252252,0x222002cda5255394,0xa4a4a440a8094954,0x9494948150286062,0x5252202525202503,0x112cb90060,0x9020c20ac72180,0x248090562c9860,0x106055141019c557,0x2c62222597226662,0xa44849961d988ab1,0x6158240499a4b112,0xc795e4232622a581,0x5a1a15dcaaa9b156,0x2259722002c2622,0x2c000622c226262,0xa04b164408c4a9e4,0x488888954b268888,0xb1e8954e529102,0xa02522522050c044,0xa440058b4a404a06,0x6262665876262622,0x8ccc4c8498989891,0xa195cd89980912bf,0xb300090000002658,0x7200000138018278,0x9300512180024080,0x4805a2e205a255bc,0x9960c802e2bd9098]) = true := by decide +kernel
theorem c792 : R 792 8 (p [0x1,0x11111333152c22a4,0x44ccc4c04b0af122,0xa049890b11252bc8,0x4988a91d2ad1124a,0x917b15602444444c,0xcc548ab152c22a44,0x4ccc4c04b0ac120a,0x49890b11252bc84,0x988a960568603124,0xaad1b15602000240,0x480001100912b4e0,0x2404800111030993,0x48a809013840948,0x2128100926aaaaaa,0xa1704ad3d61aaa0,0xa172a9cd05af394b,0x7cd65613b2488888,0x999829156c212556,0x8c8a911333136151,0x1313153615721262,0xa2ad854570b1d863,0xb124888889988a91,0x133313012c2b0489,0x89889295e424c454,0xb02b43018925567d,0x8ab01000c0000022,0x7972c0a0c0000020,0x2c0ac72158001840,0x402b03008302a8a0,0xb00ce2b196301222,0x227972022262202c,0x4226262022266620,0x259b220426255f22]) = true := by decide +kernel
theorem c800 : R 800 8 (p [0x222222666,0x2b27891522266626,0x25844c4c4958092,0x5e424c474ab157a5,0x8d104492b152ad25,0x99a221a00b643334,0x34364016c8692362,0xb4364984395b21a3,0xb8ab358e8020600b,0x15222225bb4206c0,0x2226206c42262642,0x64222666026bb06,0xc024a48408800004,0x444b6e44ccc148ab,0x4922424cb5ecc455,0xa4951133315312d9,0xf21593151562254d,0x104b56d98c48c102,0x49996bd881189010,0x9891811021881b08,0x928022222223d47a,0x99501908a2222224,0x322223d447a08880,0x8f79ea0254ac54a8,0x551c2184c4,0x9416ac000282a18,0x8000282880802928,0x57254a84e0409492,0x9d2842444444ccc5,0x4b08a91133311092,0xb048a8126242c449,0x4af212622a474ab4,0x3018925569d8ab01]) = true := by decide +kernel
theorem c808 : R 808 8 (p [0x8444c4844,0xcc8c0484854cda5a,0x8db4b355c3ddb09,0x1b2db80020010211,0x1100169272325c7,0x2d24d56cd3e4d76c,0x8ccc4844c8c8c160,0x88b234c4e7c355f5,0xb9c69811f85af400,0xc4404444040462,0x29a4c8e4c7e4d56,0x4b870d3e4ff6cdd0,0x90c40480c410def1,0x1570c7fcd570b7f0,0xd5f0fe6cccd110d0,0xd263180b2dfb7443,0x43463058686868c6,0xae42d1d2604f5498,0x7b1095ec64192222,0x226662a4558ac982,0x4548899989809611,0x3131256024979093,0x11d2ac55e9634411,0x24ac54ab49666888,0x6802d90ccd0d0d90,0x5b21a48d8ad0d92,0x610b649830d1d057,0xb6c740162ac54ac1]) = true := by decide +kernel
theorem c816 : R 816 8 (p [0x2,0x2022262002120440,0xcc76cb0ecefecc77,0xd06cc76cf1e0001,0x800404480814805a,0x4960c991ca80c973,0xe2dcc9fed0030003,0x1101101101011880,0xa69323931f935592,0xe9c34f93fd911001,0x1012225cf4404280,0x24c44c050a888810,0x90a8110011088888,0x999829156c9304b0,0x8a91133315361510,0x126242c54d855c84,0x98a8ab63d2a68812,0x495b308888899982,0x9156c9304b08a911,0x3331361511526242,0xc54d855c8498a8ab,0x63d2a689302492b6,0x6121001610211320,0x3054242042a0666c,0xf682368f366ab87b,0xb612765bb4004004,0x404026cf2ccb25cb,0x2c3726ab6ccf26bb]) = true := by decide +kernel
theorem c824 : R 824 8 (p [0x400c0404c7,0x64da64efe4cd64c7,0x7cd064f4ecc4cc0d,0x400c76098219fe1,0xb4e3ef335c43fc33,0xfc3a380000000134,0x9200120000268084,0x8500505013160021,0xf8401014490aa842,0x44448488ab33052,0x2ad924b08a911333,0x1361511313136157,0x212622ad854d1024,0x92b6305222242445,0x5998ac922a444ccc,0x4c04b08989898092,0x5e424c4558096344,0x1124ac5580911036,0x110122404280244,0xcb9644c050a88891,0x8282111020022000,0x1000101100131d9,0x3bb92cb931d931db,0x34193c7910360111,0x3210362111361215,0x1323050222040044]) = true := by decide +kernel
theorem c832 : R 832 8 (p [0x444444d0c,0x4b0975c889a18a9,0x3152c22626ad7260,0x259c4c5498091d6e,0x53ca788b152a0001,0x8000044bae400180,0xa4ed24882b1c806,0x311050030502c0,0x2e1a323a0c142b33,0x3434343118c602cd,0xcd0d0d18c16221a1,0xa31abbbba04f5118,0x32f623212bd83264,0x8888091333101622,0x25cf625236224c54,0x5c91332132c4c59,0xc4c54d85016204c3,0x50b0c5f5acdb4fe,0xb35fd67f62b66668,0x687ad00580b37341,0x96862300580c3433,0xd86802d9d276d1d0,0x478ec3d88126600c,0x1144440b33688888,0x8815119102034837,0xf831f8750d20d262,0x66c5e00014270800,0x1353b9600501200,0x40580144dd00a,0xaa0263201680200,0x84851405543cb819]) = true := by decide +kernel
theorem c840 : R 840 8 (p [0x104,0x1017d266b26d32fa,0x5f627fc98ad1178d,0x111101111011116a,0xd5838982f5831b8,0x750713071313b62f,0x5e30082efabceda7,0xf59afeb3fb15802f,0x5af3820002010162,0x50009445df4400,0x440a00405a34e884,0x800000400018bc64,0x405f49b4cbe93359,0x7d67f683262b5e34,0x44e66f5df5db637,0x78766f66f6bb2206,0xc02222460a085444,0x440576d180811881,0xb1001100000000a8,0x2020be936997d,0x25d7266be68329d7]) = true := by decide +kernel
theorem c848 : R 848 8 (p [0x88888999890b616,0x218244450cc485b0,0xa9091313136150d4,0x24c4d854d08624a1,0x22202c225e3262a,0x404005ecc0888899,0x19c9beb359b2fbb3,0x69b1db35b33fb315,0xbd99222120696ff5,0xf3637eba5a4daec1,0x997dd8880184b32e,0xfa41966226601200,0x80f58a109005646,0x6828046360604266,0x24cc10248980b32,0x2edb449460042622,0x2be648c658204912,0x56664804645f0460,0x6642880004502800,0x10292001102988,0x108280252264240,0x88008400451f631d,0x7bdb4d9afeb3fb15,0x8002f78200022002,0x2200252020022050,0x10016202d1af4424]) = true := by decide +kernel
theorem c856 : R 856 8 (p [0xc02,0x600003a00c44,0x4005f49acc980,0xc9b4c99ad99fc98a,0xc82208088191ed8e,0xdddd8ed7fdb4d8ed,0x9fd8ac0000002809,0x97dcb002800905eb,0xa3b84080496005,0x120024280491502c,0x2a1408ee04042428,0xa06dc2aa17ec0cb3,0x332fb91332f3a419,0x6226863646828021,0xbfe9065a18980a3,0x9b030213002ff820,0x90400a44a00440,0x40a0012040042502,0x811008010011bc01,0x286cd10908897ec,0x800b088a0810a889,0x81b1089998808090,0x2131000000003121,0x2c2b042800000080,0x496190a0000222c2,0xa14084088b02f90a,0x28122484bd0a6426,0x5999a1a1a10b0166,0x5ef683255a1a4c01,0x603261a4c1968680,0x2c946a35b40d8923,0x4ec4498126610c11]) = true := by decide +kernel
theorem c864 : R 864 8 (p [0x2224,0x2444ccc54b0982c8,0x8999898096115262,0x42d24892a11a8498,0x90b012c686031258,0xab01000003a04404,0x480011100010401,0x132170f22e36859,0xcd0c239167f42ed6,0x444848c91333212c,0x260723244ccc4c04,0xb09092185a485a49,0x1924a64693132123,0xad0c0604b2160200,0x400080008008,0x8809c3ca1ec984c9,0xc3ca11d99fc9dac8,0x8909192266642474,0x984c8c9133313212,0x248490c2d242d24,0x8c8d262642495a19,0xc49642c84088091,0x143110113387b43d,0xb307b339d37c23b3,0x3fb3b58000010001,0x1100131d93bb930,0x5931d9335b34193c,0x7800001002000200,0x2220270f287b2607,0x270f2847667f276b]) = true := by decide +kernel
theorem c872 : R 872 4 (p [0xcccdcd0,0xc46188c629602cdc,0xd0d0d18c16221a1a,0x31abbbba04f53d83,0x2f623212bd832662,0x3a3a08f47429ec63,0x69be3a3a3a3b20,0x28d87bc346c760da,0xee7bcb5ef709ea7b,0xddd9c95ef2d5a444,0x44f49a18a9611522,0x2a4d0c4c04b08293,0x13130124bc8fe4c4,0x54b02b7301e92558,0x5d8ab016666330d0,0xf5a10b01660f61ad,0xd0d00580c341968,0x633005928d681b12,0x469d888126610c11]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (A (cs c0) (A (cs c8) (cs c16))) (A (cs c24) (A (cs c32) (cs c40)))) (A (A (cs c48) (A (cs c56) (cs c64))) (A (A (cs c72) (cs c80)) (A (cs c88) (cs c96))))) (A (A (A (cs c104) (A (cs c112) (cs c120))) (A (A (cs c128) (cs c136)) (A (cs c144) (cs c152)))) (A (A (cs c160) (A (cs c168) (cs c176))) (A (A (cs c184) (cs c192)) (A (cs c200) (cs c208)))))) (A (A (A (A (cs c216) (A (cs c224) (cs c232))) (A (A (cs c240) (cs c248)) (A (cs c256) (cs c264)))) (A (A (cs c272) (A (cs c280) (cs c288))) (A (A (cs c296) (cs c304)) (A (cs c312) (cs c320))))) (A (A (A (cs c328) (A (cs c336) (cs c344))) (A (A (cs c352) (cs c360)) (A (cs c368) (cs c376)))) (A (A (cs c384) (A (cs c392) (cs c400))) (A (A (cs c408) (cs c416)) (A (cs c424) (cs c432))))))) (A (A (A (A (A (cs c440) (A (cs c448) (cs c456))) (A (cs c464) (A (cs c472) (cs c480)))) (A (A (cs c488) (A (cs c496) (cs c504))) (A (A (cs c512) (cs c520)) (A (cs c528) (cs c536))))) (A (A (A (cs c544) (A (cs c552) (cs c560))) (A (A (cs c568) (cs c576)) (A (cs c584) (cs c592)))) (A (A (cs c600) (A (cs c608) (cs c616))) (A (A (cs c624) (cs c632)) (A (cs c640) (cs c648)))))) (A (A (A (A (cs c656) (A (cs c664) (cs c672))) (A (A (cs c680) (cs c688)) (A (cs c696) (cs c704)))) (A (A (cs c712) (A (cs c720) (cs c728))) (A (A (cs c736) (cs c744)) (A (cs c752) (cs c760))))) (A (A (A (cs c768) (A (cs c776) (cs c784))) (A (A (cs c792) (cs c800)) (A (cs c808) (cs c816)))) (A (A (cs c824) (A (cs c832) (cs c840))) (A (A (cs c848) (cs c856)) (A (cs c864) (cs c872))))))))
end Cp11u2d4
namespace Cp11u2d3
def R := chunk book p11u2d3 p11u2d4 876 11
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d3 i n := chunkSafe Cp11u2d4.safe ok
theorem c0 : R 0 8 (p [0x539ddc,0xfe094288252e20a2,0x14094188251b,0xc40014428850510a,0x240401468f91b442,0x893502a2946d1620,0x5f0a24d4289511b1,0x4000028b9ddd1609,0x40029ceedb303a4c,0x41440024825000a0,0xa86200a214400282,0x88080a8b56fb851a,0x3e46d1a2027020a2,0x545295186bdc3786,0xf0d7adff743f291b,0x47948d6bc458816c,0x6f3102bf0de1af79,0x68d63c0531ac7888,0xdeb3d446e5b3946d,0x1b3446b5b3458b6e,0xecf0d7a35ed16d98,0xda34403e35a8d1b2,0x528d92d5bee3588d,0x6a358d1027d14b45,0x2d1025a56aa408ed,0x52810c07e958a501,0xda5c2c406ed40674,0x6880be8b6ce8b5a2,0x2b6b468d1f20276,0xa01ba2d5beede36a,0xc404600001441280,0x539ddb660749882,0x88004904a0014150,0xc401442880050510,0x10019a2ddb0aa3e4,0xa8b56fb85107b47c,0x850da34403e4144a,0x8a52a30d48888889,0x2b8fdc4e455a189a,0xb3524ad5b7644445,0x8457a1899a911222,0x6a58c4c4cd4a8963,0x56df9211ad5a806c,0x8a8b566a859a816d,0xf95143e59af4566b,0xdb62805c00002882,0x5000a73bb6cc0e97,0x1051000009825000,0xa0a1bc4074288510,0xa2141440401468b,0x79c6d16200f0a214,0x42a8f91b44289516,0xa54529511ad5a916,0xa85aa18a462b7bd0,0xc542dbb005a16285,0x49152862916ad62b,0x58ad62b5620076fb,0x800dac56b15aa96d,0xdb6edbd715b6edb7]) = true := by decide +kernel
theorem c8 : R 8 8 (p [0x888888b1c7,0xfc480b4313566a49,0x5ab6ec8888b00f12,0x3d0445a91161631,0x313352a2585835a9,0x313352a2cd4ab350,0x304928172cd7a2b3,0x5e53141560940880,0x529c2184c40,0x4408829c14609418,0x825022a5bb70a588,0x8027c00004852573,0xc4488b500032007,0xb20200d215c03302,0x3a4044901822000,0x144128539dfc8,0x92820a200001441,0x285057410051a214,0x1440401415668810,0x551c21545b664d4,0x289350a2544e951e,0x6a00144128000053,0x9dfc8092620a2009,0xb4a09704a0093000,0xa0a86200a345b76,0x15470c5152dbb0a2,0x4d428851a2141441,0x44802a8b6cc2ba8d,0x1017810512a274a8,0xc35000a2e7773982,0x5004a0014e7773f8,0x252620a2008f4a08,0xb04a00870000a04b,0xc40144289516b29,0xb000a345b6640414,0x4282acd10202a344,0xa8c35aaa72e7f6f5,0xd39aaf354142e250,0x41d39f2ebfa73407,0xfaaa0a1700f74db3,0xac2d5b6736a8cd35,0xa6d9e5acaa314002,0x8825004a0014e777,0x3f8252620a200774,0xa07304a006f0000a,0xa86200a21440cd1,0x6ed85516d99516b2,0x9b0a201440cd16d9,0x854516a4144282ac,0xd10202a224a8c352,0x2225a4458e3fe240,0x5a189ab3524ad5b7,0x6406b2222c2ce862,0x66a44488b1eb79c9,0xab11515a4d4b2cb5,0x26266a545a819d9a,0x9566a0609516adb3,0x66bd159af6d8a063]) = true := by decide +kernel
theorem c16 : R 16 8 (p [0x1440,0x8834c19e00140cbc,0x2184c400c7022740,0x1760140b3c21500a,0xf62004f80024c282,0x810e07f20037901a,0xc0288510a5384018,0x74417e4d5a293502,0x2141405701f81010,0x1124060016094128,0x551c2184c4,0x94288250aa38429,0x2b98520949a82502,0x27400282a1880002,0x8288080282b92810,0x1251249610800000,0x5102214dff6d981,0xd2e206200bb004a2,0x428286f10000510a,0x2141440401414358,0x81005316f38551f2,0x3588d924d412b187,0x19214a4846b104a0,0x940000002a8e10c2,0x6204a1441285516d,0x9852573095482dc1,0x293504a000944850,0x5431000050510100,0x50572502024a2492,0xc210000000a63e40,0x48510225040a4016,0x60000471cf415202,0x14140a4289010,0x5050310a2340760,0x40444ef29e524d40,0x8911e520952b6ec1,0x28000000551c2184,0xc4094288250a2094,0x92b5aa00000471cc,0x31025000a04a4040,0x942b92810125124,0x9610c4447470562e,0x13803d0479ac25e8,0x5300af81b1c160cc,0x113bd1d1c1602f47,0x358a3d0342c051ac,0x606b11b4786f113b,0xc4794f35e52c9588,0xb3334341952ddb60,0x30d0c45a8b25e62c,0x960ca96edb054ae6,0xb5aac459b9a0c9,0x5bac16089d86230d,0x6582c34372d60bc,0x5368e8022600c11]) = true := by decide +kernel
theorem c24 : R 24 8 (p [0x44,0x44444e3f26e62cd4,0x92b56e1b3570f83b,0xc92911111151bccd,0x4a216c0eb24a44d4,0x9a9313566a5459a9,0x512242d59ac580f9,0x5166a545a839d9ac,0x56f3b351ac62b72c,0x6b1ca0df2a244444,0x4495c7ee2722adcc,0x4d59a92522222c22,0xa379899892522ca4,0xd4b189899a9512c2,0x439788d6a595b295,0x166a859a8d8a358e,0x506f9512a3440000,0x28b9ddd160940029,0xceedb303a4c41440,0x24825000a0a8620,0x3a14428800505101,0x51a2dbb0aa3e62,0x8a96dd8512a2d428,0xd16f3850da3441ce,0x544289514a5461a,0xe52395ee57b95bde,0xf72bd6ddd1220e37,0xac5ea97b948a9239,0x72e5cb972d1cb972,0xe5cac41bf972d5aa,0xa5b76dbb006d8250,0x62094294e10a4ae6,0x14b1126a0441cee4,0x4008800529c2184c,0x40440000282a1880,0x28288080282b80,0x9e04040449018220,0x441285104a1545b6,0x61495cc25520d704,0xa4d41280000253a1,0x5470861311204a00,0x14150c40001414,0x40401415c9408092,0x9d24b08419745bff,0x458f9a385ceea58a,0x971fa973bb9ddcef,0xe5ceee7f73bb9ddb,0xdee3f73bb8fdceee,0x7773fb9ddb66e777,0x3bb7fc096e7771fb,0x9ddc7ee8b713b8fd,0x8b8fe8b6edc7ee8b,0x62defa2468a5a296,0x8b6edbdef136a441,0x8e958a553f52c152,0x45a91a3468b93e88,0x20dad16b468b74e8,0xb78d8810e8b5a2d5,0xb76dbb6adbb52dbb]) = true := by decide +kernel
theorem c32 : R 32 8 (p [0x1076adff6ac78b,0x582c54b87d4b87d4,0xb8fdc7ee3fe2e3f6,0xf9b87dc7ee1f71fb,0x87dc7edef71fb7cd,0xc7edbf6ff83bdc7e,0xe1f71fb87dc7ee1f,0x745b8cdc3ee8b62d,0xef70fb16adbb6dd9,0x1129222a4404dc32,0x6083811111152e20,0x285d93040c088881,0xfe44cdc702020799,0x11115226ad04cd40,0x88932902a2444404,0x4c64a19b97080e3,0x22222222a405a182,0x9092adc36c93c484,0x9152226822c148b8,0x4c84b610902ddb22,0x22a4058982953615,0x1312423498295361,0x5311e52c148dd212,0x5cb61182474ab93,0xd96f29e3a4a48888,0x88b18f1202d0c4a5,0x9a91120819111610,0x10b77a16b1922244,0x5858c4c4ca4a8961,0x60d0759313312a2c,0x44ab11e53ca79491,0x1220952b6ec12800,0x551c2184c409,0x4288250a209404d1,0x7278525730954b6e,0xc129256a00000271,0xbb6150c494288001,0x904a40400942b928,0x103d24a2492c2122,0x202e3faa40489091,0x3330524ad5b86d8e,0x1f6f992520285bf6,0x40481fe444ccc149,0xca6d84949a91566b,0x15b8e44c4cd4a9ab,0x6cd9ac56df955926,0xa54d854d9622c51,0x2a200145ceee7304,0xa00940029cef8430,0x98828803ed283dc1,0x2803cc0002832188,0x2885101345b6e15,0x45b671454b6ec289,0x516a000268e10a20,0x2a2144282acd1020,0x2a344a8c35222222,0x22a405b9829256ad,0xc36c70fb7cc92911,0x1131202dcc149ca6,0xd849489a91526ac4,0xcd4a99a950d242c1,0x62b83ca8b61516ad,0xe71ac49ab058ae0f,0x2a287cb649e2545a,0xb6ed9e8d62352951]) = true := by decide +kernel
theorem c40 : R 40 8 (p [0x770de,0x1b27888d2bc45884,0xac6f0d7bca58b70c,0x6a56ffb89f94849f,0x86b1e22350f111bc,0x35ef394c6a5e7d5d,0x98bd16c95b2d46d9,0xb2dcbeca358d9ca3,0x588d8a35eed6f38d,0x62c5bce352b16f18,0xd63142363588dda3,0x5ec97098d62c5b96,0x352b16f18d6287c8,0xd7b15bce3588d4a3,0x58c50039123248a9,0x2212352454b76c8d,0x56ddb70d4b6ddbde,0xe9f235423e458915,0x2454b76c8b94d4b6,0xdc8beaf6c553176b,0x72c8b83d4b6ee2b8,0x3d8c5dade762dcb6,0x2de38a11b52de76d,0xdb9be4b7dd4b78d4,0xb6edb76003666669,0x2e1f745b118e8a64,0x30d0d1599a4b111b,0xd14cb61a18eb4568,0xb0d14d50d0d1176b,0x79e14b4588bb46b1,0x6a11b6a1b45a228d,0xdb085a845d0b542d,0x50b143150c5aa85b,0x6ee3f42d5c7ee7b7,0x1fc571fb8ce2d571,0xfc16ad62b58ad62b,0x8cdab6fe2ba2d8ba,0x2e2b5719a96ddb6e,0xd8b7bdd1716ac571,0x9c44290686e19704,0x5d99a206f004092e,0x2a0dc45a2038e810,0x4044d8a00f773445,0xe3ad044b8ab4456,0xe22d114008021640,0x8262101c710dcb60,0x2c45999a1a1a0cb0,0x122dc3812a5b6ec0,0x580b01e62c0614b1,0x183246eb05237604,0xa96dbb0502e59b9a,0xab41960a46ec095,0xadb760b0d0d06580,0xc09643cd0b796f1d,0x65b06608c0982200,0x75ceeef703a0094,0x9a29603d0129,0x5c9e024022600001,0xc580842881d03a1,0x46289500008a2144,0xa88500101510a2cb,0xd622b5ee1bc3786,0xf0d4bca58b70c6a1,0x6ffb8cf948d23c45,0x8843c217c3786f0d,0x4bc746a1e3a364f1,0x1b3d946d9b2dc7ea,0x2358d9a2348d902c,0x6a8d1b946a5cade3,0x1a946a11a972b78c,0x6a5cade31ac46a11,0xac72837c6b162dcb]) = true := by decide +kernel
theorem c48 : R 48 8 (p [0x44404809352424,0x4ccc1492b579fb63,0x87dbe64948090120,0xa3921226660a415b,0x8293522ad149ab1,0x98adc72a02e58491,0x8254d5b664d49ab4,0x526ac662b83ca9ab,0x6cd84c56dd95356d,0x9d9260a54d854c66,0x22c092a2d48b542d,0x50c52315c1e86ab6,0xee2d715b7edef74f,0xa1aa14342c50a923,0x15bb646ea96dba1b,0xad5ac56b15b8ed5b,0x6715b76d5b66c5ac,0x5707b56d9c56dfb5,0x6d9c56eda96dda96,0xdbb56dd8001d73bb,0xbdc0e80250000226,0xa581545b660252b9,0x3c04804fc0000188,0xb0328b6fc2881d0a,0x275b6e145a8952a2,0x56085516d9800035,0x10a25442a8b6cc28,0x8101605516d9c51a,0x2cccccd1cc61eb21,0x8aedf868b085c76e,0x33642cccc37a1eb2,0xd862b15bef0858eb,0x345868b115b2c496,0x8b115a8c3ddade76,0x7b0c862c2164b15b,0xc70f46b18a13b81a,0xc62b7dc6a1cadf76,0x6acd5a817e891a29,0x68a5a385bdeed74b,0x5a916a95b761374,0xac52a9c295ca922d,0x48d1a3470d16d9b5,0xa2d68d16d9d1f2c4,0xbf45ad16b55b6ed,0x6aa96dd84cd4b7fd,0x4b1e2a5b6ec54b15,0x2c54b9edc76e7be2,0xa60b171db9ed4b17,0x1db7bdbfee27745b,0xa7f6c16ffb8edcf6,0xdff62dff63554b6e,0xd8b7ddbeec58b7bd,0x4b6edb77110a49a1,0xa1b871c1336881a5,0xc55ba1a1f271d35a,0xb8a9447372da1a0,0x25fdc5c55a08f344,0x58edad046394b445,0x93b047ca1b9735a,0x204c319886005b33,0x1170fb9cd88b3118,0x68a6430d0d15a6c9,0x9ac45825ed65a299,0xc343599ad1622ed,0x72dc2968b1176c34,0x96a8688ac46ce56,0xae0f6ab2d16628d1]) = true := by decide +kernel
theorem c56 : R 56 8 (p [0x88,0x889495416b4aa729,0x48888001674aa4aa,0x7294948815012929,0x2ab0a25225062255,0x394aac294948151a,0x8601d43294558815,0x742a4a064a45a888,0x8815eb84d02a2220,0x1214a4a40af5c268,0x169ca2d7a1634a64,0x28b51102bd709a05,0x4445a14116a0540a,0x8888088b4cdd40ac,0xb4ea2d5b85196a2d,0x600000cc8218000,0x4484b02b1b66001,0x9904300000a90860,0x6000010160501d0c,0x60a04b00c10ac720,0xd418286160567968,0x2c08b554e70b7ae9,0xcd555050b8242bf4,0xe70b7ae9cd61aaa0,0xa1728ce16edb7aeb,0x95c336a82d652d6,0xd9d65613b1400002,0x866410c0000226a5,0x8159e43003030000,0x88b028332086000,0x150503a18c16296,0x182159841a83050,0xc2c0acf2d0581156,0xad7af5eba1d6bd5a,0xf56b79d2a50ad855,0xd6bd5af56e17ab5a,0xadcab5b66f5b6795,0xee56f3b5caf5ef96,0xd9b56f3b78d2b78e,0x8a5621530a7a16a8,0x5aa171da18b550c1,0x719b8be2a171fa16,0xae3f71db8fe2d571,0xfb7cdc66e9f8ae3f,0x719b5719b58ad62b,0x95dab6fdc66e2f8a,0xd58b7ddbef15ac56,0xddb6edab89dc4ef1,0x36665284cedf6260,0x25014f2666e44632,0xc4c04a0a833242d4,0x6260a390304fd9a2,0x1216931168224c14,0xb282a4cd59118980,0x9043192402444137]) = true := by decide +kernel
theorem c64 : R 64 8 (p [0x370,0x47370c86a1886661,0xac109639490d430c,0x5786b16603cc11ce,0x5320431cc8343821,0xb9011ef723d0e2ee,0x8ee5acccccd1d025,0x8ac96e1c01dadfb6,0x2b04580b05fd99a3,0xa04b15802c559a1a,0x4b64016c822c046,0xb4096c802d90946b,0x11a8598c491aa590,0xa1f2888888889951,0xee56e1a658a185ed,0x1e8323d442288899,0x500a0147b0c99532,0xa65ca1774ca99532,0xe582899532a654ca,0x99632a2654ca1453,0x2f65462a57091121,0x22024804dc306c02,0x2220244c88540d88,0x4445489182a02151,0x101222a44cc8c140,0x8e836015182260a4,0x48544988c0000001,0x9904300000890960,0x5060060600001923,0x2541818000040581,0x407431b00805bc1b,0x30b029a0b032955,0x111012b548091113,0x330521255b86d927,0x890920256a90122a,0x444ccc14a9b0aa0a,0xa9aa4558ac90b991,0x313052a6c2ae6a4c,0x14a8ae16ccb04a99,0x6c4583a54488889c,0x7e444dcc59e9256a,0xdc364ae1f7139252,0x222222a3799a92d6,0xb792d226a4d4989,0xab352cacd4b29121,0x6acd62b79d9ec56f,0x395164a545a839d9,0xe8d6315b96352e56,0xf19513a7689d4ade,0x3713badd29d6a842,0xce752f13b0529d62,0x8509da2dbf3a15fa,0x275ad16a762b6ed2,0xb78d0b78dbeec42b,0x6950b78d2b78dac5]) = true := by decide +kernel
theorem c72 : R 72 8 (p [0x4,0x448489009b860d80,0x44441af226442a06,0xc42202444549182a,0x215110122024445,0x5aca305023a0d805,0x44833e193226c226,0xa48548dcb002242,0x4440480913730523,0xa85b86d915b7e474,0x835e44405b982952,0x1f2d915b7e544048,0x91313052a6c2a24,0x2485988d92c148dd,0x2a43e5b24f12a02e,0x4693052a6c2a67a3,0x5b963529004cb999,0x239b860352c1170d,0xd5b1011a5cc8539,0x6f0d62855cdc489c,0xb411c0e8ccc8809d,0xc19b6ee3bcdd0b79,0x216a707111111113,0x330521255b86d927,0x890922a445488999,0x829536151154354a,0xa91562b2434e54c,0x54a8ae124204989a,0xb052a6c2ae2ad431,0x64c572b6fd96c458,0x3a547b86f0de1a87,0x948d23c458868c6b,0xde52c5b86352b7fd,0xc4fca433fc3786b1,0xe0cd8d63c446bde5,0xa352f2db3cd46b5b,0x2d4691b2d58b6eec,0xb71fb28d636728d6,0x2350b56fb8d62350,0xb1aa35ec56f38d7a,0x3528d7ad5bce35ec,0x56f38d62c5bce352,0xb16f18d62d401e35,0xec56ed8d62c5b963,0x52b16f18d62d5b76,0x54aa12a84ac95219,0x792e132adb76fbb7,0xe4f1745bbccab6d,0xc326550956218f92,0xe132b864f12b85a9,0x50c5c56a1878adc7,0x2adb392df76adb36,0x285bef25bcedbb73,0x7a1f325bc687cb7d,0xddaf15bcec5b96c5,0xbc6d401e1836ad50,0xb543b64c54315bf6,0x860b8fdc7e17b6ae,0x3f71db71dc7f15c7,0xee338b55c7f05ab5,0x719c5745c5707c56,0xae338adff8ad62b8,0xcdab78e4b7ddbef1,0x5b7ee0f8b562b8cd,0x99a4813370ca0306,0x4c4ccd004d0bb280,0x24d017f24622cd0d,0xcb0606c62602ccc4,0x62c8409262a50049,0x9ab4112602808248,0x9301b964410b222a]) = true := by decide +kernel
theorem c80 : R 80 8 (p [0x22,0x2024048889998290,0x92adc36c93c48490,0x12b5480915222666,0xa54d854c564870c,0xa80b962a46a9515c,0x244c4c14a9b0ab9a,0x93052a2b85b32c12,0xa65b1160e9512222,0x22226e62c1492b59,0x9db6387dbe649488,0x88886f33d25ac949,0x6913522626ac14a9,0xb0a99ec56f395325,0x2a6adb367b15bce5,0x45929516a01f67a3,0x58c58c78d4b95bc6,0x54437ed5aa16a876,0xc98b550c18a85c7e,0xe3f6ae3f71d86edc,0x7ee1faae3f6f9c57,0x1fb8cdab8cdac56d,0xfb7ee2b58ae7b8ae,0x576aef78ad64b7dd,0xbeed5c4ee2775bb3,0x34942679fb130128,0xdf93334213394d8,0x9809401266680dba,0x31306cd81b19a212,0xc931568224c54a0,0x93356260a480492,0x1a0888a999980b34,0x443d62b15bef0658,0xc56fdc0971d86ed,0x9836eccd110658ac,0x196330ccd0d0659a,0xc5921c116cb315a0,0xcb218ae0f8cac161,0xef6d85bdb79a0c99,0xbb116485cdb02b05,0xa44404809111333,0x524ad5e7ed8e1f6,0xf992520240483664,0x44ccc149ca6d8494,0x9091568a4d59ac90,0xb9950172cd48c12a,0x2b848a9313566b16,0x48654cd4a9ab6cec,0xb5260a54d5b66d99,0x5b7e54d9622c512a,0x2cccccd1cc61eb21,0x8af3f868b085c76e,0x33642cccc446f43d,0x6729c3421642d15a,0x1a2c456cb0cd622b,0x5187bb5bcecd619a,0xc9842cd62806e1e8,0xd63b603f0358ed6d,0xd8d4395beecd59ab,0x56f3c44477715823,0xd1cb624ed6e1f1d7,0x3dbbde24c40dee2b,0x47a39ec394f92c4,0x9e8e2b0d7a3b6c19,0xedb0646b18adbb84,0x2358b58e7a358ed6,0xf38d4b95bc71179e,0xc96f3f6d52dbbe4a,0xa5b6f1150f9e7b15,0xbcfdb792f6d8a017]) = true := by decide +kernel
theorem c88 : R 88 8 (p [0x6a45aa1,0x6a862918ae0f4355,0xb76f278adbf6f7ba,0x7d0d5115889d0b14,0x2a48c56ed91baa5b,0x6e86eb56aa5b76d6,0x2b71dab6ce2b6eda,0xb6cd8b58ae0f6adb,0x38adbf6adb38addb,0x52dbb52db76adbb0,0x88b222341b65b863,0x7acb12807887c688,0x6c6c42259e206686,0xb316c86522a3659a,0xcc454b236c885ec8,0x335488b646c49b25,0x659aa42db365b963,0x608d9b22132b336c,0xb35b3672f403dcf7,0xdccd6441e836cb70,0xc201ee771a20b1a2,0x7e1018d66472980,0xdb25cd6c8d6366c8,0xd62565ad9b2dc722,0x62b2d6ca765b2368,0x9123654042ca8d96,0xc8592a28c16cd96e,0x5859a364a8a222d8,0xa1c27d16a23d4444,0x40a8f7287fc0687e,0xd34bdd28b503ee88,0x888f502a07cc03de,0x995296b6cd32bd6f,0x3a654caf5bce9595,0xb67672cd44a4ca88,0x152b2b6cece54ca9,0x54145028d90cb21d,0xbee1bc378695e22c,0x43d63786b1e52c5b,0x86358b7fc3cfca43,0xc7c3786a1e223786,0xb72f83be366f3eae,0xcf45b257808db365,0xb97db46b1b21db1a,0xc58b6ec6a11a3628,0xd63b603e3588d623,0x58c50a98d62c5bee,0x3548d62c5bc6358c,0x509d8d623588d631,0x4047dc3786f0d7ad,0xff743f291bc35af1,0x1621d71bcc43a7c3,0x786bde5a37839e35,0x8f111bc56cf511ac,0x6ce51b46c8d6b668,0xb16ddd9e1af46bda,0x2de71b4688d92d5b,0x76346bd1b458817c,0x6c94a364b56fb8d1,0xb25ab6fc6b1a2468,0xa5a2968e16f7bb5d,0x2c16a45aa56dd872,0xd2b14aa70a572a48,0xb523068d1a3868b6,0xcdad16b468b6ce8f,0x96345ab6fe8a96ed,0xd16ddb56dfb6fdad,0x5524441c7224026e,0x1836011110122644,0x2a06c42222a448c1,0x5010a88809115226,0x6460a04e5306c02a,0x28d08742a0602854,0x4488540910f44600]) = true := by decide +kernel
theorem c96 : R 96 8 (p [0x1bcd1644ee8,0x36cb70c201ee771b,0x6786b42202741315,0x96a8808448d95010,0xb28d2b2d586912b2,0xd52ce541b9406a54,0xb3951b2d90b25451,0x82d9b2dcb0b346c9,0x51ee2868e139a473,0x70c06a58ee63ddd1,0xd08809c358f70d1,0x37a72de1ac5396f4,0x173173544042246c,0xa9cb43a8a12d465b,0xc1c545182f7372c3,0x8ef1512222222268,0x135b0524ad5b86d8,0xe1f6f99252424426,0x722203d0cd48cb4d,0x2324d49ab358a263,0x2a66a54d5b664d49,0xaf3526acd4a99a95,0x32d8adc72a2c74a8,0xb5017b2de6e5c56e,0x5f1dcb34a8911111,0x11373160a495ab70,0xdb1c3edf324a4444,0x4455b98292d6c25a,0x44d5acb56ac14b2b,0x61656242d59ec56f,0x3953252a6adb361b,0x158d560b25c26545,0xb0a8a16f1b3d1ac4,0x6a52a3ddccd644be,0x836cb70c201ee771,0xa25b1a257e1298d6,0x64404b25cd52cb71,0xd39680d629672973,0x5b2360acb5441b94,0x6b142246ca80859,0x51b2d90b2545182d,0x9b2dcb0b346c951e,0xe1bccd6449e836cb,0x70c201ee771a24b1,0xa247e121f0d66440,0x4b25cd6c8d63652c,0xb71d3b280d629672,0xd92e6b646b5b3646,0xc54b307b41b9406b,0x14b394891b2a0216,0x546cb642c951460b,0x66cb72c2cd1b2544,0x888090126a484899,0x9829256adc36c70f,0xb7cc9290142dfb20,0x2423f24244ccc148,0x2b610526a4561aa9,0xaa4d58cc56e39501,0x72c248d52a6adb32,0x6a4d61ac526ac662,0xb71ca9ab6cd84c56,0xdd95356d9d9260a5,0x4d854c6622c092a3,0xdc3786f0de1b1788,0xb111d8d7bca58bc9,0xc6a56ffb89f9488d,0xc467c3786f08bc6b,0x1e2235ef2d1a9796,0xd9e6a358d9b307be,0xca358d9ca35ab51a,0xf62b79c6bd1a946b,0xd6ade71af62b79c6,0xb11a946b16a02b1a,0xf62b83c6b162fe31,0xa958b78c6b16adbb]) = true := by decide +kernel
theorem c104 : R 104 8 (p [0x22223a3a3a0,0x587cb61b862bf6e1,0xf1d15d8ade348d6b,0x1d05796c96e3c19e,0x3b064ae1159c7472,0x98e5b06450f10be3,0xa27bd30646c01e1a,0x22f1adc787bda46b,0xde5a4610fcb78ef2,0xd2b8796f372f8ef0,0x73d99999a3a08b01,0x63560cb2962dc381,0x2dff713b296157b3,0x34729832cb604b2d,0x6686822c058b7ee0,0xcb05812c146b4196,0xb025828d7a3588d,0x4a358c19237598a1,0x155c0993c5989572,0x7f74371148e6e180,0xd4b02a7e1bc36385,0x46835ea72d01a953,0x968d1b1c364a272d,0x1a9523a1b88a202,0x77272d404e5a9cb7,0x83b806e9067b9b96,0x1c77a08b01622ccc,0xd0d0d065809174dc,0x952db7602c0580f,0x316030a588c19237,0x58291bb0254b6dd8,0x28172cdcc5a24b41,0x960a46ec0952db76,0xb110d06580c0960,0xf9f772de5bc7796c,0x1982302608c40d52,0x9c35b863786b12b2,0x29fee88e1af491af,0x33430d8a8966c903,0x3243d41a34819aa4,0x3d1a3468d14d90d6,0x6a906468d6e58d82,0x23468a5c86a11acd,0x7b96f73371148e76,0xf80d4b1c293147f7,0xd63dc358f30d62d,0xc4786a5145c70a1d,0x9b88f0d7bc9cb489,0x8b88a4007bc8b99c,0xa69c84b5196f0710,0xcd18cf7077c38ef,0x111881aa4386b70c,0xac8a0f86f09ff904,0xf7103548251ee44a,0xcd0c35480100db2c,0xc109408182de3468,0xd621094690d60758,0xd1a35884091a35b9,0x643508d65236248d,0xe53dcb7b98f33711,0x48e6e180d4b16786,0xf0d2e2bc3589701e,0x1af619b9396f2252,0x262e42900348b990,0xa7212d465bc1c495,0x18cf7372c38ef125]) = true := by decide +kernel
theorem c112 : R 112 8 (p [0x22464916245,0x49152de722e9b0f5,0xb72d4b78c62e3132,0x2e9b17d8b2d88b1d,0x49152ddb23754b6d,0xc8dd13b89cd4897c,0x446efb22f2352e83,0x10787fd8b162de76,0x2de762de362de752,0xddb52dcb52db7520,0x5beeb3c35af0d6bc,0x362f11621eb1ac5b,0xfee2717bf0de1bc2,0xbf1ac7888d6e1f3b,0x7c6b74fa60f679a8,0xd6b64691b2d58b6e,0xecb70fb68d63643f,0x6350b51ac62bcfc6,0xb11ac46b16a15b1a,0xc62bb7c6b11ac46b,0x16a0431ac62b6ec6,0xb162dc31ac58fd1a,0xc5ab6ec5e636c8db,0x23457765bfe354d9,0x6e38d4b64506352d,0x91b00f1ae1fb2e1f,0x807d95300f70fb7f,0xdbdf00f6e38d73bd,0x96ffc03dcef6601e,0xdffb315c3f668b8e,0xdc4f668d96b668b8,0x7dc4f66cb7fecd17,0x1db89ecb7fecb5b2,0xdff70f83becd96ff,0xd9a2e3b763d96ffb,0x7fdb9765ab7fdc67,0x65bfee1f6f7d9536,0x5bfec461e358b16e,0x18bbd2d14b4528ad,0xe8b89d2b6dc53e95,0xaa573ba56f9d16f9,0xb9de8b6ddceedf37,0x13ba7c43ee776ae7,0x7713d16dfb7cdab8,0xce8b5a2e276ae336,0xffb5a2e276ae576f,0xf879dad5a2e87713,0x8c2d8b74dbde3786,0xe3036617f8bed1b,0x862f76e180bcc5df,0xa7b868d159b0d157,0xb220a2e176027fd2,0x85c2672129b1090c,0x47e821b6e3a02080,0xc3ef645d7c2e71a2,0xe3b22df61a4585b6,0x2d74b2dc7729f394,0xc06a5169d9167912,0x3421d01082ae8cdc,0x76e58015c807e8c1,0x5b961e36e58042e6,0x874c8397dccdc2cb,0x48e6e180d4b03788,0x6b1e61ac4b80a0d6,0xe3a72d01ac5396f7,0x4332202113172144,0x422467a8084b519,0x6f07125460bdcdcb,0xe3bc497b99b858e,0x91cdc301a962cf0d,0x2e2a835ea72d01a9,0x5396f44332202413,0x172144042e4e5a80,0x9cb5196f07125460,0xbdcdcb0e3bc497bb,0xa21b88a47370c06a,0x58b3c37906bd4e5a,0x352a72de6e644e5,0xa08950b86c371144,0x4e2465a8084b539,0x6f7372c38ef7014d,0x20cf7372c38ef411]) = true := by decide +kernel
theorem c120 : R 120 8 (p [0x111111115202c35,0x829256adc36c70fb,0x7cc92911110cdc80,0xb0d60a4e536c24a4,0x4548a9016266a54c,0xd4aac93560b15c1e,0x54d854d5b6765893,0x560a46e9521f2d92,0x7895016d9b65b2dc,0xbb344a8e6636fdbe,0x6edbcc83471aa1cf,0xbc7ee41c197e0caf,0xa103947ed10afc,0x56ddd1041816dfb7,0xec4d103440b6ff20,0x87ee8b5a2d62d553,0x9aaa72e466754142,0xe60cbe9cd39af341,0x6e85ccc35584cd01,0xfc0b98354142e641,0xfbd6504fc25e889,0x55e5291291129291,0x65695535292ab,0xca25522002525255,0x4d4aa728f528ab11,0x1292910a92910110,0x2a050c01938590a0,0xc000ac7218018004,0x4418198e43306461,0x41414d94908664d0,0xa0ccc20004484b00,0x84d0a632007b2c12,0x4058181ef02026,0x18ff0de1bcc358b7,0x1141ac539680d18d,0xa72deee66e2291cf,0xe701a96219910108,0x98b88a20211232d4,0x425a8cb7838809e,0x8c17b9b961c77888,0xb01622c0580f3160,0x30a588c2d2375809,0x174dc1d52de36020,0x60b11622d2588f29,0x6230a588c2d52de7,0x60245d370754b78d,0x809174db37343419,0x60b02582c4434196,0x7b0259ef772de5bc,0x7796c1982302608f,0x70de1bc3786bde52,0xc5b96352b7fdc4fc,0xa45ffc3786f0b0c6,0xb1e2235ef2d1a979,0x6d9e1358d63646a9,0xb224f6223bb2efbe,0xca358d9ca358b11a,0xf58b79c6bd1a946b,0xd62de71af58b79c6,0xb11a946b1620471a,0xf54b76c6b162dcb1,0xa958b78c6b1521d7]) = true := by decide +kernel
theorem c128 : R 128 8 (p [0x444440,0x480915202dcc148e,0xa16e1b6456df91d2,0x42448480921202dc,0xc14a9b0a88091522,0xa45589829536150d,0x42c5bee48590c90b,0x99521f2c864f12a2,0xb846885c90b2192e,0xf2a43e590c99a54,0x87cb3d1adcb1a94a,0x8810204095024489,0x1ba060d56e19182d,0xbb717818206a8142,0x489123740b92304,0xb92a548b523740b,0x6cc8c102db31ab8d,0x4d0c91a7a1f32669,0x5c315bb6a5b96a5b,0x6ed40cf111047a38,0xac11e8e5b1276b70,0xf8eb9eddef126069,0x716638ac11e893cb,0x60cf1d833d1c561a,0xf118e5b1148b96f8,0xea96ddc45b234784,0x3663b6d96e3d99b1,0x1796c56e3f6d52db,0xbe3aa5b6f115ab6c,0xf96c572df6de3bdb,0x62818c8090120240,0x48889998296016e1,0xb61182584048090c,0xfc80b11692c148dd,0x2c02e536c2304b00,0xb9202404866e4558,0x8b4560a46e960172,0xd846096016df9131,0x3052a6c2a1059305,0x2a6c2a6330dcb812,0x40fb02040812a048,0xc923740f16fdb70c,0x8c1739bb3c0f1020,0x4686848c923740b9,0x4c8c103c4aa12284,0x8dd02e48c102e440,0xed62b83dab6ce2b6,0xfdab6ce2b96f6b72,0xf6b93da83dc88809,0x1101035489998296,0x199fb6118258404,0x809212622cc14b00,0xe16c2233b2c222b0,0x40ff60246e913330,0x52c0305b08c12c10,0x193052a6c2a69e3c,0x372e022640f32242,0x4444804dc306c022,0x19f9112122400022,0x2219b91011a44c14,0x8890a89b11011991,0x8281438c1b00b12c,0x8000066410c00c00,0x22025814199043,0x33067600000648c,0x96060601d0c6c020,0xd818580608500,0x10160534160192cc]) = true := by decide +kernel
theorem c136 : R 136 8 (p [0x2222,0x240276f83090221c,0x39101221c1911431,0x3611012221bfb131,0x92420a448c640b01,0x848101ec899008a8,0x3090242446006660,0x266e194012626622,0xccc37b4043244815,0x9820e836141506c6,0x8224cd59a001b0a0,0xa834292002062082,0x268220a444444454,0x80b0d60a495ab70d,0xb1c3edf324a44444,0x377202c35829394d,0xb09291356a4549ab,0x56ddd96a4cd4a99a,0x955926ac162b83ca,0x9b0a9ab6cecb126a,0xc162b83ca90b6cdb,0x24f12a6adb36cb65,0xb9766895166663ac,0xd1111590c51b9c11,0x60316ac4571d8dbd,0x90b0dad99a2216b1,0x9822c060ab096686,0x85acd4eb96e08b35,0x8adbb82a85bc6cd6,0xcb44566b11590c5a,0xb1159ac2dedb117b,0x6f1566acd5ab6cc8,0x889091113330524a,0xd5e4ed8e1f6f9925,0x21b3a11b1910d7ca,0x8d6c88999829196c,0x2324d5ab6eca1aa9,0x266a54d5b66cd62b,0x6eca89ab5266a54c,0xd4ab9a93052a6adb,0x36ccadbf2a65b116,0xe95103540810254,0xa912246a81824408,0x10254a9182db7220,0x6a887c0b8ec37604,0x8d502dbfaae2f220,0x5c76e7b23550bbdc,0x8a122dfb6fd81830,0x5db6cccc248b6dd9,0xa220cb0122dc3862,0x30054d5602d15a14,0xc419632460470c04,0x8c01535584b34441,0x9602260c30123560,0x956dbb0110db406,0xdd82c321235626b6,0x42de6e5c70d2f8ab,0x1ad8081720cc84c,0xdc362642500499a2,0xb322311033100522,0x124c8c4c85822120,0xc93408da08932128,0x24c052cb592222a]) = true := by decide +kernel
theorem c144 : R 144 8 (p [0x1111111201370c1,0xb00880910e6c8899,0x9182a10506c420a4,0x48c650a8184a1511,0xeec889991828139,0x4c1b00a891322150,0x3094440446002024,0x48090122226660a,0x5805b86d84609610,0x12024393202c4580,0xb052374828172d84,0x6090503c48090121,0xbb915622d158291b,0xa58060b611825805,0xb7e4435f6260a54d,0x85425b260a54d854,0xc661b9702480ee40,0x480911115226660a,0x4750b70db22b6fc8,0xe935242c662b71ca,0x80b961245bf65487,0xc90e6c8899982939,0x4db08e9115843258,0xc9521f2c264ba3ca,0x8693052a6c2a6331,0x260492502040812a,0x48c923740f16fdb,0x70c8c1739bb3c0f1,0x20476e848c92374,0xb94c8c103c4aa11,0xad914246e8172460,0x81722576b15c1ed5,0xb6715b7ed5b6715c,0xb7b5b97b5c9ed40e,0x644444443b34026e,0x1836011012222644,0x20a0d88448c650a8,0x184a151113231942,0xa061285444cc8c14,0x9ca60d805451011,0x180088888888ebc7,0x5644ccc149e063a7,0x781b60e8c73e4e8f,0x21cd90121c7930e2,0xd9829051bfb94db0,0x6f6e8f20a44558c8,0xdadb8e54c24a81fe,0x7f226ad15982939,0x4e4b94db14b6dc87,0x2e253260a54d854c,0x661f1702480de444,0x44804dc306c0221c,0x99110e3c89101088,0x886ee445519b8e85,0x40c850a88889a932,0x215033a3d1101199,0x182a1408c1b10a8a,0x5900666624266e18,0x40926622ccc38b62,0x440466485a8c1420,0xea305628688a488c,0x1420ea3122022404,0x2305227c98361151]) = true := by decide +kernel
theorem c152 : R 152 8 (p [0x888090122226660,0xa424ab70db24f121,0x2404ab7ec8091522,0x26660a54d854c564,0x8f8ca80b962a46a9,0x515c24540b13560a,0x54d855cd49829515,0xc2d995b7e54cb622,0xc1d2a2444548a911,0x13330521255b86d9,0x27891152a3e722a4,0x5488999829531415,0xda3e322ad24a8ae1,0x22a0589ab052a62a,0xe6a4c14a8ae16ca5,0x4cb622c115533333,0x34444962b247bf04,0x580c9ab12768f6d8,0xab4966688892c560,0x8b01892c559a1a22,0xb35822cd622b351b,0x15a24b21921a7892,0xc864d5893966b218,0x8bdb622f6dedacd5,0x8a95c254aa14284a,0xc99326e95823d771,0x7c9e23d31e7951e5,0x8f1caa12a3c39326,0xe957324ab52b15ac,0x5bad5b6715ab6cc4,0xde2634325c2687c8,0xd3dbd7242ee87cc5,0x6eded6e5ed6a570e,0x1220244048877e44,0x4cc8c150a81b10a8,0x8888888a013abc1b,0x88091220211231,0x942a061285444c88,0x540c251101118008,0x89a901224244cccd,0x5c3edf320285bf64,0x4874e444cccd49d,0xbedf49293522acd6,0x28dcca88182cd48d,0x52a2d410644d61ac,0x566a545ab7dd9ac5,0x6dd951b24cd4a8b3,0x52a2cd622c452a2c,0x462b9cd88b0e8d99,0xa2204b09802c2619,0x9c3ed261c3ee3b6e,0x3b611830e1f52dbb,0x6c70fb7ce14b387d,0x99c3fce1f71dc1d6,0xc70fb7ce0ab8edbd,0xed90ce1f807b439d,0xdb21c7ed90d0e77e,0x71df38fd9c7f1ccd,0x5ab70f20b6fdd9f9,0x7073f9982448112,0x731be79c5c3e36f,0xc8206ae37cf31be6,0x75be6ec72b8df303,0x8df373be38ff00e3,0x8fdc7604eb5fae27]) = true := by decide +kernel
theorem c160 : R 160 8 (p [0x188c9739b11692,0xccd11025b200b643,0x74962dbb69312768,0xf4db08c1892a5b76,0xd9278c29692d248c,0x3387e04b64016c86,0x9235c3ed0e776c93,0xc61c7f1430bdb643,0x425e71df21671fc7,0x3152adc3c83c5d9f,0x90738e6609120700,0xe1de2de3717e7193,0xc47b63cfc8206ae7,0x1ce3044e37cc0e01,0xce295be78e3fce20,0x710b8ec09d2bf5d8,0xe404809012024444,0xccc14b00b70db08c,0x12c2024049090162,0x2d258291ba5405cb,0x6118254070901202,0x4848ab11622c148d,0xd2a02e5b08c12a03,0x8489886cec14a9b0,0xab89829536153198,0x6e5c09204d901202,0x444444ccc1484956,0xe1b649e24260aed6,0xfd91562b247ce540,0x5cb1522dfb2a2b84,0x8a911333052a6c2a,0x22a05890b052a6c2,0xae424c14a8ae16c7,0xbc4a996c4983a494,0x810204a8123248d,0xd03c5bf6dc32305c,0xe6ecf03c40814254,0x8c923740e123040e,0x16a548b51b191ba0,0x5c918205cb14325c,0x2687cc9e287cc572,0xded6e5ed727b504b,0x91111110fdd009b8,0x60d8044048889910,0xa81b10a009130f2d,0xa8980a151131230,0x542a06c42a226646,0xa04e5306c02a248,0x85409888c0044444,0x43f3226660a424ab,0xc9db24f121245480,0x921261f5b3052a2b,0x85b24e92a82a4558,0xac91e3953152a2b8,0x4809334560a4e536,0xc21f7f099c982951,0x5c2d84669532d87f,0x1c1d2049b3312133,0x70c204933116661f,0x5b12202171566822,0x4c55a07868c15a08,0xa3056666266a8808,0x4c488c14104a2404,0x2305227c98361151]) = true := by decide +kernel
theorem c168 : R 168 8 (p [0xcccccd0d0d065809,0x176fc0952db7602c,0x440d56602dcd0448,0xb76d82c1160a05cb,0x116e682255a08ad6,0xdbc3434196030259,0xf0a1da24f2de703,0xb2d83304604c1103,0x540810254a8fec8b,0x79c8dd2206a81025,0x409102440d523540,0xc114181da0488122,0xdfb02dbf62c48a12,0x3550b78c8d5aa460,0xdd23548d5666622c,0xd1102580916e1c01,0x535580c33349861b,0xdc0952db76c802d8,0x446770c048b3442d,0x812b5bb6c0600b01,0x3376180916fd89fd,0xa04b64016c80bfb4,0x1de6e5f156081c11,0xe60205ca22222222,0x2d432b5b868b5e8f,0xed0c8421944445ab,0x5bb686516a193375,0x111116a1903a8679,0x104f688b51b8e085,0xc8d1a8b51681d45,0xbcb520891ba44448,0x4dc306c02222220,0x2880844444051011,0x101088a912168460,0xa8540d8854c48c15,0xa81b10a92c80111,0x110120244ccc1492,0xb56e1b6387dbe649,0x48880901226660a4,0x15b08290126a44d6,0x1a93192a612544d4,0x90b198ae5b2a02e5,0x84916db95356d9d9,0x6a4d94a9a8953198,0x8b024a8d55553973,0xfbafe9cd5057b98d,0xbfaaa734e6a82a1c,0xca734e6ab2d016d9,0xd536cebce56edd36,0xcc0b6ce0e5a6adb3,0xaa314888a9012222,0x6662b2789012adfb,0x202454889998a909,0x62a4260aa9aa4558,0xac91ef90903058a9,0x1aa424a857c8a816,0x26acd4a8b352a3cd,0x498a91d2adc362b9,0x7e91d66b11622951]) = true := by decide +kernel
theorem c176 : R 176 8 (p [0x102040952a460d5,0x22040812a0488123,0x540c12206a8a7c0e,0xd0246a816df9102e,0x3b6246aa16f19142,0x46ad503060c8cc88,0x8880901226e60a47,0x50b70db22b6fc8e9,0x11212024849b9829,0x5361510120244558,0x9829536150d62405,0x82917099521f2d92,0x789501723490b059,0x2e132a6c2a43e59e,0x8d6e58d4a5462223,0xa38ac11e8e5b0454,0xb70f8eb16f1c1188,0x1b1c5608f118e5b0,0x454b76f8ebd6f1c1,0x1e8e2b007a1af2d8,0x33c760c8d6300468,0xa6e39e8d6e38d4b1,0x1796916edf2952db,0xbe3aa5b6f0440b9e,0x5b15c1fca78ef298,0xa0ab222024048090,0x1035489998296018,0x75b6118258404809,0x120244ccc14a9b0,0xa88a915622438360,0xa46e960172d84609,0x60119191522ac45a,0x2b052374b00c16c2,0x304b00b914993394,0xca9a69531986e5c0,0x920538102040d52a,0x489123740c1aafd,0xb2305b76e2f03040,0x81420489123740b9,0x23040b92a548901c,0x8dd03048c1023231,0x47a192e5343e64cd,0x43e54b76d4b72d4b,0x6dd4828c88888809,0x15202dcc148ea179,0xfb6456df91d22019,0x1101242405b98295,0x36151111522ac4d0,0x232a642543589305,0x2a43e5b24f12a662,0x362b0592e132a43e,0x5b24f12a43e59e8d,0x623529318888e8e8,0x23c4600f2d822a5d,0xbfc758b78e08c0ff,0xe06c74112bc4600a,0x9abcb60cf1d833d1,0xd1c461af2d8cbc76,0x328d6303588d43cf,0x46bd1a961ef2de52,0xa5bb7c754b6df94f,0x2d8addbe5255b6fc,0x748c1e52d5b76444,0x4440489998296017,0x6fb6118258404809,0x100ca07fecc048c1,0x222ac437f6324604,0x658c24b00e122668,0xac648dd2c6125805,0xb7e28b267299534d,0x2a6330f93812409f]) = true := by decide +kernel
theorem c184 : R 184 8 (p [0x24489127449dc2,0xef776b8982548951,0x2e4f12258a53b844,0xb92a44ac1127689d,0xc225c95a2544d16d,0x9d1f2c68b5a2db35,0x2ddba2dbb2b060b5,0xaaa580b116666868,0x6822a5b6ec0580f3,0x16030448d560246a,0xc1152dbb602060b3,0x734112b045809176,0xfc115ae176030d0d,0x12580c11643c2bf6,0x893cdc3efac8608c,0x1182304608c111ad,0xff823ca54b6ee04a,0x96dbf2962def8124,0x60f298531036394c,0x9e3b0254b6df8abd,0x1fdc09e8e8e8e3b0,0x278ac09e85234577,0x1c946a51a8612f0d,0xe4bca790f29ee822,0x45b86260898295c4,0xe260a96dd896db95,0xaa25b6e244a51275,0xb6fc4a896db95127,0x449d125449512db7,0x4a2b712852954a85,0x4953a47eb95fba19,0x239b860352c59e6e,0x22835ea72d01a953,0x96b73712272d044a,0x8d0c8809cc90b501,0x196f70a8d920ca72,0xd0e3a8cb5383bb86,0xf0de1a57888de1af,0x794b18b98d4adff7,0x13f29207f0de2235,0xf111bc35ef2d1a9,0x796d9e8b64af151b,0x66cb71fb28dd3672,0x8d1b146bddade71a,0xf46a51af62858c6b,0x11b246bd92e131af,0x58b79c6a562de31a,0xf50f91af46b11a94,0x6b1266662284cdc3,0x81244c40481e48c,0x65182840942a6620,0x5b32230508128cc9,0x6501182c4432419,0x260210249908acd1,0x111818bba19239b,0x860352c110d2467a,0x9cb406a542a205b7,0x70d44e5a0352a432,0x2027220277296483,0x29cb438ea32d4e0e]) = true := by decide +kernel
theorem c192 : R 192 8 (p [0x888890a01370c,0x1b0088910108880a,0x202220234230542a,0x6c42a6b28c14092,0x83601105d2c80111,0x110120244dcc148e,0xa18b7b6456df91d2,0x209912120244dcc8,0x4a9909510120244c,0x4d02323ac84864e4,0x84908d62364b2193,0xc4693212a64254cf,0x46b11a9498c44474,0x74711823cb608a96,0xe1f1d62de3823103,0x63a08f11823cb60c,0xf1d833ddc46388c3,0x5e5b1978ec651a34,0x8d623508d7a35e8,0xd4a35ef2d8addbe5,0x3c7794b505bf2d8a,0xe0fe52a5b97c754b,0x6df94b56ddb33333,0x744116030454b6dd,0x88b334112b04580c,0x11602cd0d04580c1,0x1603045808d6862c,0x8618b31862cc794f,0x29e53ca608916fdb,0x152adb782246ab15,0x2ae4f853111ca64f,0x1d83bc560ef42988,0xe8e530478ec09e2b,0x27a14d98e6ffc45,0xea30279ac09e81b4,0x46b11ad46b1e1aa7,0x8ea96dbc4992df7e,0x2aa6ac4992ec3e53,0x12608916e1896db8,0x91224eb6df8953a5,0x44b6dc4893a24eb6,0xdc4c12a24a896dbd,0x11275c4e25b7ed44,0x9512d58954adb72b,0x564b7dcad513c48f,0xd72bb33311668886,0x832c048b70e04a96,0xdbb01661f5c30e2e,0x18091832a5bb6c16,0x4b0523759a22295,0x860245bf706580c0,0x960235a055ed0658,0x2c0960bcb79b97c7,0x7815f0658a957c9c,0x923058a91111110,0x542e13202d0c5484,0xb11522a4444148cc,0x113ac04888829056,0x262a42588829051a,0x4cc4a8b1672de52c,0x44f11e60256091d]) = true := by decide +kernel
theorem c200 : R 200 8 (p [0xccc0588b34343419,0x64315b87025c76ec,0x7642c064b7ed88b3,0x10eda24956832c16,0x2b94e04ad703b056,0x2cd6c910d8ac198,0xadc766a45bf70254,0xb6dd9ab505fc3458,0x92d06582c0960b64,0x5bed116cb71eccd6,0x6b06622c56e5c098,0xb362280056390c00,0xc0cc21f80111060,0x56390a0cc020d810,0x122c0c0a0ca72141,0x4c640186598003ef,0x201cb9601e200242,0x890126a58078860b,0x4c0809b331cb7cdb,0xd7907304e0142071,0xb7f8e78baff1ce61,0xdf00a103c71b7f8,0xe71cd16d9d1c315b,0xb74417e078c11344,0xd103c7059f45ad1,0x6b148888888a9016,0xe64315b7e442f220,0x205b99091d642474,0x888a9016266e191d,0x642432b1a4c8492b,0x2124acc46c964246,0xa9254316f64327e9,0x2503c5988d623589,0x316215b311230360,0x4b64016c868accd2,0x588c34096c802d90,0xd16cb4516c86ad90,0xd161bff676c0952d,0xb76c8adbf803b5bf,0x6d845b7f0a588c51,0xb2dffb2d59bff165,0x90a16e1e109f320c,0x112940e01c6dfe66,0x71c822700e01c6df,0xd1c6b8071b7e25c4,0xf45c9e06ae36fc0d,0x5c82d5bfe068a1fa,0xef7222224244804d,0xc306c022226205a3,0x542a06c42a22220,0x248c15010a8888a9,0x1152202c43b460a0,0x4741b00886e8808c,0xc8c150a81b10a91b,0x9600444443322226,0xe60a4dc3217b70db,0x85642729a448488,0xa1621c7b058adc7,0x2a6c2a43e4888460,0x4880a16fdb107d82,0x9394db0883634982,0x95361530abc6b052,0xa209c2edb02ff34a,0x99e8d6e58d4a40bb]) = true := by decide +kernel
theorem c208 : R 208 8 (p [0x204081420489123,0x740c1aafdb2305b7,0x6e2f030408142048,0x9123740b923040b9,0x2a3f7223b31d591b,0xadb76e3817246081,0x73546663030e3c97,0x9a16e3c9e2842d6,0xa5bb6a5b96a5b6ea,0x419ec405889880b3,0x1122f92301267498,0x4116c8b19988b342,0x133a4c2049337422,0x30508128cc906501,0x182c443241926021,0x24990a202230311,0x10122024040d5226,0x660246090102442f,0x2622cc04b00bb7d8,0x91fa5844558874e,0xc048b70cb1809601,0x19791522ac45a2b0,0x122dfb2c03058091,0xaa5805b7e2f72679,0xf9370dbe9059d9db,0xf0dc38fa40c76224,0x58856d0a6204b611,0x830054d56c866693,0xc3a3812a5b6ed90,0x5b08c18622d25a4,0xc29871dc0952db76,0x246ac0153558091,0x72bc29602448ae2f,0x368843b64060db21,0xa1b8fcdcbe08bb04,0x1e3980816e1e4183,0x8427c12db7120720,0x81ccce227073e06a,0xe01c839c738896db,0x8976381aa06a81ab,0x8e60914c5df81bfc,0x3814f099813a07e,0xb7cc88888aa01370,0xc1b0088091111108,0xd910a81b10888ac1,0x230542a06c42a222,0x460a808544455888,0xe8c1408483601511,0x75a21503622372c0,0x888090122226860,0xa424ab70db24f121,0x2404ab7ec8091115,0x24d0c14a9b0a880,0x915e5245582c9709,0x950172d84789515c,0x2454989ab052a6c2,0xae17393052a2b85b,0x8c12a65bcdcbe3a,0x5449999889e84cdc,0x3081244c0599883e,0xd115118284094262,0x1dd912c918c933a4,0xc20491030d99920c,0xa023058223b44948,0x324ce5308124cd45,0xc688088ccdcb06c6]) = true := by decide +kernel
theorem c216 : R 216 8 (p [0x3333334411,0x822c060cb0122dc3,0x812a5b6ec05999a2,0x8c116030658cc09,0x632cd0d04580c196,0xb025828d6862c86,0x1eb0584ac1796f29,0xe3bca60c91bac54a,0xb6de049182c54ab9,0x3f20e6641cc12240,0x818355d9e060d571,0x7e39cccc12240817,0x2060e39cc1380700,0xc1c7231bc938078e,0x7952a40c13addb02,0xe5cc4440d8e822a7,0x88c1152463e7b045,0x4b70f92b1713c118,0x81b1d04788c11e5b,0x678ec19eee231c4,0x61aa96ddf2d8cbc7,0x6328d1a046b11a84,0x6bd1af46a51af796,0xc56edf29e3bca5a8,0x35f96c5707f2952d,0xcbe3aa5b6fca5ab6,0xece9d4a952b89cea,0x53ade342060d574f,0xa182e337179d7205,0x2a53a94e91028609,0xd73468a5a246ed14,0x3068b94a950a1f28,0x78a5f2854a16dba5,0x6ed8172e7b86f0de,0x22a4695e22c48c63,0x786bde52c62e6352,0xb7fdc4fca48bfc37,0x86a1e223786bde5a,0x352f2db3d14695b2,0xd46d9b2dc7eca358,0xd9ca346c51af76b7,0x9c6bd1a946bd8ade,0x71ac46c91af64b84,0xc6b162dcb1a958b7,0x8c6b142de31af46b,0x11a946b13a752a54,0xa75bc695c4e75091,0xaadbb731a182e337,0x179dba45b3a94ea5,0x3aa4ea18276ed13a,0x968eda2860d17295,0x2a14a85bc697ca15,0x2df742db74addb23,0x56ab112246366666,0x822a5a16b0523760,0xea96f1b056666e22,0xa5a16b0122e9b83a,0xa5bc6c059b9a1a16,0xb0583ac16221a0cb,0x3d812cf7bb96f2de,0x3bcb616c1183b044,0x888889998296016e,0x1b61182584040910,0xcc988b3052a02e5b,0x8c12a221f9b10eb,0xd8291ba54d85405c,0x91522ac45889ec14,0x8dd2c0305b08c12c,0x243f18393052a6c,0x2a6330dcb81240d3]) = true := by decide +kernel
theorem c224 : R 224 8 (p [0x1dc3786f0de1aa78,0x8b12418de62352f2,0x923ff0de1bcfff1a,0xc7888de1a9796d9e,0x6a358d91aa6cc562,0xdbbb3c352d9ca358,0xb51b1468d4a35eb1,0x6f38d7a8468d62c4,0xbe3548d62358b12,0x3d8d7af59999a4b1,0x18e86868b18c8599,0xa4b111bd0d0d18c1,0x5a2b458686868c6a,0x87bb5bced2604a96,0xdbb545f2358b581b,0x16048da8be61ee58,0x8a3961ebd8888eee,0x8e8dbca608ed6ddf,0x18931037ba3a394,0xc11e030fabe8e8e8,0xedb117a4c60d8b03,0x58ede42350ed6fbf,0x3dcbdca7b6f35cbc,0x95ef6ddade7ee1bc,0x364f111bc3786f31,0x1b9ca48efc348e7c,0x446f0de1bcb46e72,0xdb31788d9e8a36cd,0x9e1b96686b162de3,0x1b246b152db71b4c,0x7c8d1b146b1da358,0x8da63e46bdca346d,0x1ca35ebdee1bc364,0xf111aa7888de1bcc,0x46e729237f0d63c4,0x46b1e223786f0dce,0x5b662f45b3b7a28d,0xb36786e59a1ac46c,0x51bb46b11ac46c51,0xbb46b11ac54c11af,0x728d1b4728d7af48,0x9192454915245491,0x6dda98246a91ac8b,0x122a48a922a6091b,0xbb62a98bb48a9831,0x5cb18bb58a96f3d5,0x52a5b76dbb52de76,0xf3e52395ee57b95b,0xdef72bd6ddd12246,0x77ac5ea97b948a92,0x3972e5cb972d1cb9,0x72e5caa5b7795b77,0x96ad552dbb6dd911,0x101024048081aa44,0xccc14b00c3adb08c,0x12c2202404809133,0x3052a6c2a222ac43,0xbf60a46e95361501,0x724548ab1168ac14,0x8dd2c0305b08c12c,0x2dbf18f93052a6c,0x2a6330dcb81240db]) = true := by decide +kernel
theorem c232 : R 232 8 (p [0x444,0x474747429e530454,0xb6ef80c11881b1d1,0x454f01823d1d1d1,0xdb622f018c1b1c37,0x948d263f151b8a60,0xf2dcbdca794f35cb,0xc756f2952ddb622c,0x45999a1a1a188c63,0x16224c325fb11e6,0x2c4608a96dbb1180,0x2a60b0523758976d,0xcd0c4608a9802c14,0x8dd868686812d9cd,0x1cb608f511730640,0xc41123064cb11622,0xcc459a1a1a188c09,0x602d1588f316230a,0x588c29622c4b76e6,0x86230c4608a9830d,0xd0d0259d27cd1d0,0x479691bb0640c411,0x23064cc444598e53,0x47a3a36f644988b,0x31db608f47476419,0xb3176f4747645598,0xeb3c76cd6dc3ca62,0x2f6d893d8a60c545,0x6d9f2dcbdd472f2d,0x5accc4588b344434,0x3458c642c4b3924a,0xf622c4ab6e886868,0xc60b1154b6eda2c6,0xd6231154b6edaa2e,0x1b3176c345868c6a,0xe6ad1d1604f545c3,0xb72c451cb0b56b3,0x311622cc461a1a1a,0x2c63216253c9251b,0x11624fb59686430d,0x18c16c926da2c19d,0xadfb6230254c16a8,0xadb3868b1154c349,0x812d515b6765a2cc,0x9b3515b670672c4,0x51cb064cc4441de8,0xe8e8dbca608ed6dd,0xf0189304978b31d1,0xd1db608f01813d1d,0x1114ef01803663ac,0xf6db2493da48fedb,0x6736c1e5b97b94f6,0xde6b978eadedbb5c,0xb6ccc4588b311868,0x6868b18c858916c4,0x5890ed65a1a1a319,0xd271b5a2c2968b1b,0x588c343458623115,0x4c1b2d16604d9a8a,0xe632e588a39632e5]) = true := by decide +kernel
theorem c240 : R 240 8 (p [0x622c45a2b11,0x852c4614b1183aa5,0xb6ed445cb3337115,0x30c46188c62982c0,0x59b9a1a1a3182c44,0x34346357777409ea,0x238616bd884af616,0xad2246291da454b6,0xec8a9aa46a93dc8b,0x122a48a922a6a919,0x19ed8aa62ed22a6a,0xc56dfb18bb58a96d,0xdb16f1b6edc5ea5b,0xf6dfb52a5b76dbb5,0x2dbb6ddb33334962,0x24ff27dc3434313d,0xe319d26c448937c9,0xb6d04cf68625dc63,0x525bbeae189570c,0x49f824bb4635121d,0xcc6d27993be14b13,0xae2939e36b118c53,0x59d27149c647f68,0x23bc09237d11adcc,0x190310137233c193,0x2c4588b333434343,0x118c603cc588c296,0x230a588c62982d44,0x5cb1123cd0d0d18c,0x161a1a1a31ab9a3a,0x4f51173065ec425,0x7b064cf70de1bc35,0x4f111bc37988dce5,0x24df26df71152378,0x6f0dce5b67acede8,0xa36cd9e1b966868d,0x1a346a51b4c7c8d6,0x23648d5235eb126b,0x8dc53046bd624d31,0xaf508d1ac588d7af,0x588b116666868686,0x2318c05a2b11852c,0x4614b1183aa5b6ed,0x445cb3711530d0d1,0x8c16221a1a31abbb,0xba04f51173065ec4,0x257b064cc4447474,0x729823d0a784c118,0x267c0d882257a384,0xc19e8e8e53117a38,0x4c051b03588d63c3,0x78e8d0aa6ef2d2bd,0xca54f29e53ca5493,0x2f96ad622c45999a,0x1a1a188c09602d15,0x88f316230654b76d,0x88c095305829172c,0xdcd044ac311812c1,0x48dd8686430d0258,0x2f3ffda3a04f2d23,0x760c818822460c99]) = true := by decide +kernel
theorem c248 : R 248 8 (p [0x2214c47472,0x9823d1d0a7b208c1,0x4ae06c7411e853d8,0xa60c11e8edb047a3,0xa3b2286b18923638,0x6f1d1b4a70f29e53,0xca794c1123779695,0xee52a796ad888823,0xd1ca608f4746dec8,0x9305278b31db608f,0x47476419e8e8dbd0,0x47b14c188bdb622d,0x98eb3db6cd6dc3ca,0x7b6f6de531162b9e,0x5b97ba8e5e5ab599,0x88b1166230d14c86,0x1a1a2b4d622c5236,0xb2d14c861a1a36b4,0x588bb70c2968b1b5,0x88c34456a22e61a2,0xc311b395ab83daac,0xb45981227b86f0d9,0x3c446a9e22c4a3e3,0x786f311a9794946f,0x86b1e22358f111bc,0x3786a5e7d5d98bd1,0x6cedb3146d9b3c35,0x8d9ca3588d8a3768,0xd62352a96db8d62c,0x4a0e3588dda3768d,0x62358b1f235ea11a,0x358b10038d7af489,0x1924549128ba922a,0x48b6ed4b6dc8d528,0x991624549152454b,0x6dc8beaf6c553176,0x9152dbb8ae0f6317,0x6b1625076ddb7ad4,0xb79eac952dbb6dd8,0xd4b79dbcfdc378,0x6c9e22354f111b5c,0xa46f0de6250fe1ac,0x7888d63c446d72d1,0xbc37acc5e8b676f4,0x5b35d436cd9e1ac5,0x8b79c6b11b146ed1,0xac46b1625071b525,0xc8d623628dda3588,0xd4a9489192454915,0x3848d552454916dd,0x942c8b122a7091ba,0xa48a923b62edc245,0xca98bb48b1283b7d,0xdcdec62ed62a5b6e,0xdb76281b11e62c46,0x14b11852c46314c1,0x60a46eb1122cc461,0xa1a188c630166e68,0x6868c60a46ec3434,0x346357347409ea22,0xe60c818822460c99]) = true := by decide +kernel
theorem c256 : R 256 8 (p [0x1999b9a0cb018686,0x22cdcd06582c3434,0x44196330d0dcb4ad,0xd60bdddd0244a974,0x1a96efba0dbaec7a,0xa9241a9715a96e5f,0x3270234240d864d2,0xebb6e7e9ea47f715,0xe96e5a3440d84e5a,0x8408491008850052,0xca10769e7fff691,0xadcfeebcfffed3cd,0xcbe29da033233424,0xd829ba224d711b7,0x3e694bfa91ddc8ed,0xcbe6648e29db2207,0x3322772752305e68,0xe3a9cb50006cd1a,0xddf9adcf1b346f51,0xa4731ae471adcb88,0xe8e8ea802a5d37d1,0xd0a4a6f1d1d5017a,0x3a048d84236a2b86,0x8d8e5aa6ef57721e,0x2b27b94adc3c478a,0xa1e63366b77e6b73,0xd8f56253362e4762,0xdcbee1bc3786e729,0x1bc37988d53c44a5,0xfc3786e71d1bc378,0xa8d63c46cf65b39d,0x836cd9e1aa6cc51a,0xc58b78c6e0d1b946,0xb1ca346c5ca35881,0xe2354b16ed8d9314,0x6b11aa58b6ec6b16,0x3110a61a21a206c7,0x14adba21a1f5711c,0x52768e868291f747,0x6d6823cd117a2394,0xb44528db144da0a1,0xf050b2288005c401]) = true := by decide +kernel
theorem c264 : R 264 8 (p [0x888aa11,0x11121052e62222b3,0xa11321052202d0c0,0x4958801a6b388d9b,0x9ed358a27a7ab391,0xd9b9644440482901,0x622b5b1312122b39,0x1052023498989890,0xb1216202c6490b19,0x242d248a8d261ad8,0x5166cd711c56ebc5,0x9ba5c8715c8f15b9,0x6142850a6429d025,0x4b0a156853214e81,0x32f4c852adbd5ab4,0xea93b04ab6dde9ed,0xb76efbd3dbaede39,0x23b6ddc561236e58,0x102840c90254b235,0x40958c0a90244091,0x32509143240a943,0x25491e255b77f7eb,0x92feb82dba6e036d,0xdb86db76dc344444,0xa8142dd440a8804,0x56340a1516a21940,0x22afa205440ac557,0x44328650ca505f20,0x2480a20151c3084c,0xd12e2312dcf13374,0xf512e4708fb72c82,0x90122226202c4c40,0x480c39e25e416169,0x160266e90122af9,0x4131016024589898,0xa09a0a86d8446691,0x7119174bcd6e7e9e,0xa45c8e45ca6cccc6,0x618ab70d0d2604b0,0x193558aaec35a1a1,0xa04b0186930cc14c,0x8d681b0246954e49,0x53e00b409643b66c,0xd711ed6ebe9721ed,0x723ed6e5ed9b11d1,0xc1600a92a5f429e8,0xe8525478e5b007a3,0xa3a0a86350c051a3,0x50f0d1b1ca56b76f,0x8af721e232788a9e,0x63366b77e6b73d89,0x4fd8f562e4762dcb]) = true := by decide +kernel
theorem c272 : R 272 8 (p [0x1cdc9,0xc458362848881a9a,0x5d76dcfd2fbf28de,0x9715b72d88921186,0x961c6960c6924221,0x1230da1ac8c67882,0x8d261a8951d25068,0xde4821a1666cd6ef,0xd96ebd97dfd99b67,0x4d9715d96e5850a1,0x42adba14c853a05d,0x36142ad0a6429d02,0x65e990a5777ab569,0xd52748b6dde9edb7,0x6efbd3dbaede37df,0xb6ddc5612b6e5c40,0xd8e430078ec0152e,0x9be43057f8e53007,0x8ec01e8e81a86108,0xd12352f0d1b1ca79,0xf49e53ca7a4f15e,0x53c9798b74dba6f1,0x7fae0b62e5f62dd3,0x62e1b62dc34445a8,0x888814afe8888b51,0x12910af688815112,0x90ae6881510ca252,0x2194447a10880888,0x53700d20ebb06e7,0x86907df869071584,0x9db9690448500622,0x1defe74845a50141,0x29202c22d82bdc10,0x2447112041304231,0x44090ed3ce23e74b,0xcd6ebf3effb4f38a,0xf9ca68cc0c34aee3,0x4206a92b98d60008,0x66021b88835a0684,0x9e1af4218681670,0xd2b7900db3366b77,0xecb75ecbefece9b2,0xe2bb2dcbb3348888,0x9690162622a44414,0x80f13131115ac8cb,0xd6262eeee6cc92f,0x4f92ddf7a7b75e49,0x45d8e992e2b92dcb]) = true := by decide +kernel
theorem c280 : R 280 8 (p [0x1999a1a298ac,0x34349661bd14c561,0x8ac343118a5385aa,0x1a186bd42e136a1a,0xd0360489db366b77,0xf6b73f4f5da4a3da,0xe47dadcb662284cc,0xdc914904cc90650a,0x2a1228a099082a00,0x43a3e2087059b874,0x7ba3dddf049f8751,0xc3e2e193868d644e,0x66861a45106a0d7a,0x8d0835ea35734700,0x59d3a5bbf65baf67,0xad9d36493765c576,0x5b971110b7a3b224,0xf4746de530460b37,0x1663b204f449e8ed,0xb0476bf0fa36f1d6,0x2dbf8cedaf63a16c,0x115b668c5727c659,0x8eb3db6ccdeda05b,0x7fca4ee1e6ad7b6e,0xdedbca48b6ed2168,0x3440d0ec0e868066,0x44682257362ab874,0x11228e9bce23e6eb,0xe9ebc497e723f372,0xf9b9ecd0c91ddcdc,0xc88cd0c89dc56f46,0xaee5ad1ddcf51ab9,0xa38006cd1addfb2d,0xd71a5971ba46924c,0x6b91c6b72d999a1a,0x2980c34311622dcd,0x14c161a1a1a29aa1,0xa1b8b2654a9ed5c5,0x8f68e812254cd52e,0x23dadd72c5b90d49,0x23d4c0dd4b72d999,0xb88b42d6030d0c45,0x9b9a0cb018686888,0x2c3b198686e5a56e,0xb15eeee812254bd3,0xd4b77de9edd762fb,0xf5251f52e2b52dcb]) = true := by decide +kernel
theorem c288 : R 288 8 (p [0x3213337040,0x946832c90641a120,0xc9132182bd9157d0,0x21ccf111386e7c,0x3a5f4f5825dc48ee,0x1f26cccc84ccdcc9,0x148c161a199ba122,0x9182c34322321054,0x89b11e389b0dcf,0xeeb04b38723c372d,0x999a1a298ac34349,0x66e88a60b0d0c35a,0x29aa1a4c372d42e1,0x36ae68e812276cd9,0xaddfdadcf63d7692,0xbf6b91f6b72d9099,0x9b9229219a0b568c,0xd0c844c85082a030,0x469875dc168e34f,0x698255c391e1fc6c,0xccd1114c061a1a4b,0x16adba22982c3430,0xd42d14d50d261b96,0xa1bad5c95a3a4c49,0x32e624c158230963,0x6cd9addfdadd7d30,0x1bda5a7dae47dadc,0xb8888eeec893d1d1,0xb794c1182d1c0dee,0xc813d1d1db608ed8,0xd5d9cac63b233a36,0xf4445da368c5727c,0x60d6b1c3768d8b97,0xb681e3ca76b6ef9a,0xb5e53db76967fb6f,0x29282a8d0353a91a,0x3a11880b41168924,0x58322b3a3440074d,0xe711f375f4f5e293,0xf373f9c8fcdcb666,0x6426661ac9148d50,0x4d0ccc361228980c,0x132186648a4420a8,0x1136222f1361b9f,0xa7ac129e1c8f0dcb]) = true := by decide +kernel
theorem c296 : R 296 8 (p [0xb7691dcdc8369,0x386c33749482dba7,0x2d44ea4e0e2d9800,0xd9a35b9f35bbe37a,0x8d9a349b635c5635,0xb960000000050400,0x5b300000e3204000,0x360800396a9c20,0x474e871d52040866,0xa16efcd6e7a12d7a,0x1eac49ae85c8e888,0x8889481510188a22,0x2d44a40a880c8894,0x9489088b56dd4a44,0xe43286432088098,0x4ba52b77e6b73d2b,0xefd2e94ae4752dcb,0x88528d109d48d11c,0x8c405a08b1098420,0xa9d1001d379b9fcd,0xdfd3d78a57d379c8,0xfcdcb846884e0a90,0xd1c8cc025a24a319,0x4e208e9bcdcfe6ef,0x8debc4cfe723f4de,0x6e5b324773722033,0x322272d46ae68e4e,0x5a8d0003748d6efd,0x96e78dd23748d263,0x8d7238d6e5b33331,0x1426666648a48648,0xa06a86868848a260,0x30d0d0ef2873a004,0x4d8711c422e26e97,0x21c130e1c8f0dcb6,0x666230d14c061a18,0x8b3734529c2c161a,0x1a222980c34373f9,0xcac4bdab9a3a0489,0x53354ba5e6b73f4f,0x5524bf52e4752dcb]) = true := by decide +kernel
theorem c304 : R 304 8 (p [0x109998b7691490,0xcc9148d1109144c0,0x6098b9f0c8415002,0x26c388e1b9f1374f,0x5827fc3d4e1b96cc,0xcdcd14c061a188b3,0x734529c2c161a1a1,0xa28ae16a86230b5b,0x9695bad5cd1d0244,0xa9755a97ddcd6e7b,0xaafaa927da97a9a9,0x6e5b3331102266e0,0x81250cc10241a220,0x2049301826430c57,0xf22b180047d8725c,0x39ae3eb74dc0704f,0x7870dc370e1a1191,0x12118b969a5d77a5,0xb9fa7493cdc8edcb,0x664686892d0c88cc,0x9cb51aa1a1a11212,0xca4400769e75df6,0x9b2dcfed3c4efe72,0x3f372c888b9e4444,0x5b7460a448d40048,0xc1598b968c149890,0x29a6b388d8b8ecdc,0xf69ba7ab13ad9b96,0x444444c4c4c4848a,0x91116fc982892624,0x24434982c9724d82,0x49890b05924c435e,0xa5f24c362cd9ae23,0x8a5c38adcfd3d629,0x39e2b72f91192219,0x20b7e8881363c6dc,0xf9bd66937dc56dcb]) = true := by decide +kernel
theorem c312 : R 312 8 (p [0x22222525,0x55d4444002f3a552,0x522054040a894894,0x251292902a050c0,0x288080d8e8fc821,0xe176f1d1f8eef12e,0x370a1b71c0000c80,0x31212c0a13e404,0x8000010160050000,0x2a3200c4581427c9,0x409212064ab99cac,0x29cab75e2bbbcab8,0xde2b71ca978f3330,0xe61cc12240a12ef8,0x16dfe79c2ede61cc,0x122408902dbfcbb8,0xdbfc6df9df38dbf2,0xadd7c72dd1c03805,0xb7f8db32bb40b6fc,0xeb96c0b6fceb6ec8,0x88890934292222e8,0x62621285b6e44858,0x90b1315242d24988,0xea16e5285b94a16d,0xbc56e9b74dd6715c,0x1715cbec5ba715db,0xf15c2e0007408000,0x10280048100000,0x900222402eb9201,0x1205169275d9373c,0xb49752d2cdc72703,0x8000000009224240,0x240480090002020a,0x12e5a48109012002,0x480b004940142406,0x44b92ae672b0032a,0x5d36b1ff2b3978ad,0xc72b057222222685,0x2c48589091117431,0x526242448589892b,0x121e3aa609315924,0xc4862b99e6b77e2b,0x73e2cedd8cbde284,0xee2c75d999988a13,0x3332452324523444,0x24513018686420a8,0x11361c470dcf89b,0xa7ac140e1c8f0dcb]) = true := by decide +kernel
theorem c320 : R 320 8 (p [0x8888891141101611,0x310117dc89998898,0x81181c880b001be,0xb392d9cd6df59c07,0x1017676fb385d112,0x9282b94444440030,0x3a525057288142a3,0xd4432808152902d7,0x94a4a43281404862,0x219440a02510bae8,0x80c144b99c4b88c,0x4980c4b73f4f512e,0x370a5b71c8888888,0x99a2b012c43c5909,0x1d24244444c4c04b,0x10f162a4250b6dc8,0x29522242c4c04b10,0xb6fca8a124284ba6,0x4c485809621e2424,0x2f356ac5492a12ff,0xb2188ac540c16428,0x4bf600094301281d,0x220c0c02fb81d0,0x222004a02490825,0x242180941292104a,0x484128d020266bf7,0xeb92da97bdafd6ae,0x38b0176af3f4444,0x4a4aaba8888005f7,0x44aa4a440a808151,0x2912804a25252054,0xa1800510101b1d1,0xf9043c2f5e3a3f1d,0xde25c6e1476e3800,0x190000624258142,0x5c80900000202c0a,0x22a32581427c,0x8031160509725024,0x848192ae672addf2,0xadd78bd4ab8de2b7,0x1ca97cf3330e61cc,0x12240a12f781838e,0x70bd798730489022,0x40c1c738dbfc6df9,0xdf38dbf2adfbc72d,0xe36cf0d1c03805b7,0xf8e4aed0304ee102,0xdbf3b752814a7529,0xd4204bce7549d220,0x50814a950a542954,0xa542950916ddba9d,0xd4eeb32efb82dd4e,0xe036ddc05db7716b]) = true := by decide +kernel
theorem c328 : R 328 8 (p [0x140000c6,0xe4484b02b3086000,0x10160500600212,0xa0a018d240b02b30,0x90d2c0319819a05c,0x4605bae07ab81dc6,0xf15b8e066c474747,0x54115305be853d0a,0x4c5f1d1d5067a3a0,0x48d83158da8ae1aa,0x46c72d52ddbeaee5,0x3c554f71542c66cd,0x6efcd6e7b1eac4c4,0xec5c8ec5b9654ab5,0x2a85bee562a99354,0xac130f9542558985,0xe49592df72b05a95,0x307c56b14ac9aad5,0xb7ec50b7de4b7ddb,0x76850b78dbef158c,0x96fbb16ddb7ddc5f,0x25beedf700000c0c,0xc311800011187cb0,0x2833030004810616,0x563900cc8201840,0x40b02b1c86066410,0x12061b202454b00c,0x10ac72018c140805,0x6114bcb00ce3960a,0x14300e8000000014,0x185c848050c0c04a,0x19d240e91d03c402,0x9dba00000744901d,0x23a01401e8010109,0xa0741ef2d7a00b,0x5e9711d03276ef2d,0x5a44444444cd2580,0x96016dfb012c2222,0x226c92c04b08b291,0x313012c602584596,0xce5260258599606,0xb012309b0123a060,0xc09324244b83f2e6,0x57b95ee57b95e983,0xe8e6417b905e897b,0x9700e6583960e583,0x327ca060e583972b,0x6ff2e503072c1cb9,0x40c1cb048b83dc1e,0x44442488899a2b01,0x2c03c58096101222,0x226660258c04b08b,0x2913609602584596,0x4e5260258078966,0x58b2c048c16c048e,0x8183114090912e0f]) = true := by decide +kernel
theorem c336 : R 336 8 (p [0x8,0x8888894948864012,0xa194432894948808,0x86528cb943286490,0xa252519f28150c82,0x90a08427669d80,0x19d331d181d9da2b,0x9d82bb56e3a00000,0x91a080b40000010,0x4a20006000,0x630202d21a05880f,0x48681620197ca693,0x88c9bae4f1f288f9,0x381ecb71ca69932b,0x4cad32748c16ccb6,0x656995a64e997a64,0xc96b5eb76cc6ef56,0xad6ed9d6dbad3aa5,0xbc6e83741bdfdd06,0xdd76f1bc7dbc6e07,0xcbbbec4894a24eb,0x6dc4a12305b32b89,0x3a254993ca894a24,0xc8e85298ed089527,0x5b6e56a9d42a5bef,0xf7eb92feb82dbeee,0x5f70bb85dbeedc34,0x4444a4aac2888865,0xb0032ba552522054,0x4a44aa728941889,0x4954e502a194c300,0x4a25062018bf26e3,0x88f1b9f9373ab81d,0xc6e1936e3a521944,0x444444320c64f4a4,0xa45a940750ca222d,0x44321410ca205443,0x2088650c8094083b,0x34eb88ceb88e6b73,0xcef53afa30c7b71e,0xaaaaa8285325e619,0x1e9cd539a0a1728c,0xb9a7204c87416bce,0x509315c19b05c470,0x4c7edbf81dc15e15,0xe18b6e3d55555053,0x2ddbc3a63bac3554,0x14ce19aaf28696d7,0x93bc68ea96dfba3d,0xd1f0a76dfb75db7e,0xeef6f1ba8c30f053]) = true := by decide +kernel
theorem c344 : R 344 8 (p [0x48000011,0x90012000444002,0x4ec1061202484950,0x3b8040948204a53,0x2381315fa55c9654,0xcf6d7e95307c58cb,0x956e191111133311,0x5622a45488999898,0x889898a98ab8aa13,0x219343449931bb93,0x31f8add793327db4,0x1f921a79267fcccc,0xcc127409533d81cc,0xe399824e81c039c7,0x1cc1c138dbf0398d,0xb3e2978998cc7f80,0x78e3943b40a533bf,0x133981e3278a2222,0xd44444444444444,0x432fa25223d4444a,0x4482e209a0ddf06e,0xb8182c3a819bc1d4,0x765b8e142850ab42,0x99ba14e8174d850a,0xb42990a242993264,0x2897ab569d5a248b,0x6ddd06db77bfba0d,0xbaede378fb6de8b6,0x1a377dc40d8e4b1c,0x9608f21802a5d366,0x6b8e8e530667e530,0x7a06c25e4a352f0,0x11a954d51b1ca78e,0xa56dbf29e3aa60f2,0x1ee43ca790f2962e,0x17759bacfeb82d8c,0x8dd8c05d8b85d8b7,0xd1116a222205335,0xa222252220544443,0x2889488940888651,0x2911ea205440a108,0x8948894008053709,0xa0e2306e784d0ea1,0x11f0703867db8e94,0x86511111110c8319,0x9d292916a501d432,0x8888865010ca2522,0x190443286431020e,0xcd3b4533ae234adc,0xf3bd4ebe8c336dc7]) = true := by decide +kernel
theorem c352 : R 352 8 (p [0x111,0x112929111000ea22,0x55794a4444044aa7,0x2948948940151296,0xe14a44a2ac0ec755,0xe3eef1b9f8623cea,0xeab7a9a16e380001,0xd000000034780100,0x6000090200c00c0,0x12434800cd6657,0x22fa4e4b27359,0x7d230f9374dc2ee1,0xb26e1a2220d44a44,0x4444444434ba2522,0x25142222194447a8,0x888034268388c0d2,0x60dcf030d87507e7,0xd96e3801d000c0c0,0x280347800614101,0xd0c0c00202003a07,0x494f152020778080,0xb90fd4314ffae6b4,0x3f50b80dc2ee1b42,0xdc34444aaf288888,0x80068f44aa44a44a,0xc444aa728954880,0x7529102a0252202,0x14ef26e373f1bbf,0x9373ab81dc6e1af6,0xe38411300471a2c8,0x338208ec41404111,0x44199ca0a1bbef39,0x2f9c9635c17c617e,0x6e9f385f9b868888,0x94815111020d1688,0x94815110ca022d4a,0x4a443288088b5291,0x6adc281404a2d45a,0x8b40ea07259a95bb,0xf35b9e94d0e97aa5,0x7d186adb8e8889c8,0x88881c88888888b5,0x129116a222220171,0x4d06ef8373c0c26,0x1d40d060fa31adc7]) = true := by decide +kernel
theorem c360 : R 360 8 (p [0xcccccc12240a13,0x5781838e70d57998,0x2448135381838e73,0x8e1dc6dfc56ebe63,0x6cdb7f45b7f8071b,0x7e060e396bb40c13,0xae5b03c62dd22222,0x424d0a488880f431,0x3112126242c4c495,0xa4931252adcb64b7,0x2993562b74dba6eb,0x38ae0b8ae1b62e03,0x8af3f8bd4000e810,0x10000320500,0x210022240324808,0xc8014b493aec9b9e,0x5a49c564e4368439,0x7500000000124404,0x804821022a440240,0x88090090012c0,0x4145144064ae92af,0xff2ba64b73cab90c,0x8c21caf502822223,0x518101d208222030,0x4c440c050c69f860,0x2da59f36ce9766eb,0xb38af9c86ce536ea,0xcccd10a61a1a4c34,0x966e8868634fc343,0x43434321e52760b4,0x1192d0c876c6ee6b,0x77f6b73d89a6f6cb,0xff6c07f6f5666688,0x83ac0610b3374409,0x6030d0d0d02592c3,0x4372943558ef294a,0xd1d260ac1184b1b5,0xc2ff5c97b5c16c5c,0x7b5c2fb5c2fb5b8,0x68c84ccd25b44804,0x5a8c15916b302334,0x2041014800626087,0x3c388e1d2f0dd7e,0x721c381e1c0f0e53]) = true := by decide +kernel
theorem c368 : R 368 8 (p [0x22222,0xa44ccc455b0b0ac1,0x222266626c2a2266,0x626c2361f1a8c8a8,0xab4309892dc9d325,0xd2f35baf25c86e07,0x715c9729c9d24400,0x58400044c0046b76,0x600242066733b468,0xd9b9ece976721c38,0xad9ca6da4184a331,0x1301686262061200,0x4c548802b2313641,0x4133158d30ebb86e,0xbc390f9c5701b786,0xe7c6900012180940,0x8830300d7e0004,0x4400740492104a45,0x4300481025242035,0x281025266bf7eb92,0xda9abdafd6ae038a,0xe1b6af3f444444a4,0x4440035fa2552522,0x540035ba2522511,0x544a4440a1809480,0x940d9a71d7786abc,0xd38e4312e370d9c2,0x1d0100000d768940,0x14888840148006b7,0x2020440200020027,0x339388c9d2e46a72,0x7af9390d9c6e4e53,0x2222226660a455b0,0xb0ac122a444ccc4d,0x85444c4c54d855c8,0x498a8ab6151572d0,0xc2624c9733c96efc,0x56ebc9721ed71bc9,0xb9c935980000500,0x22424180140000,0x88b000001802860,0x306160614101902e,0x670337702dd702e4,0x32ae378b24302f5f]) = true := by decide +kernel
theorem c376 : R 376 8 (p [0x90c0000220c1304,0x300480011101150c,0x202084a0402498,0xafd2ae4b2a6cf6bf,0x4ab80e2b85cab70c,0x88888999829156c2,0xc2b048a911333136,0x1511313153615721,0x262a2ad85455cb44,0x96131264b99e4b77,0xe2b75e4b90f6b8de,0x4870e49b4f333330,0x4890254d9e060e39,0xce399824481c0307,0x1cf16f5e609c0398,0xdb3e295b7f80738e,0x79e28769d72df136,0x581e326a8001d204,0xa00002040a00604,0xa00002202c40320,0x8008140084e6727,0x119373ca69390ca2,0x3ed0872703800002,0x5004a050a4000003,0xa080012801025202,0x4204840b90b590dc,0x86e77ed5c16d646e,0xd5c2ec6436d66764,0x44444d0a58989091,0x11743131092242c4,0xc4c5cb54dd262b27,0x897295b8498aa128,0xb10f887c7ee2ca4e,0x2bc7d89b1e2cfee2,0xc63c8888a9113110,0x161131011afc8999,0x8898081092022666,0xe9b3c3d9cd6cdd36,0x701c386d9e7ecdd3,0x220222a400584404,0x844c4c40d805404,0xcc4058046bb2420,0x66733b3a5da116d3,0x59c870e2b6729b69]) = true := by decide +kernel
theorem c384 : R 384 8 (p [0x48c34ee7d03,0x548d3b7a20d821a3,0x4a8868d42837869d,0x3d86c0d4a8e1a379,0x9accd9ae23b2dd7b,0x3d6c9cbeccdb2e47,0xb2dcb888421aeaf1,0xa76be3b3c1d8d138,0x6942141a65f48a2,0x1a75f82842891437,0xb9068542261a94c4,0x496ccd9addfb275b,0xb336cf5b26ebb2ea,0x3b2dcb4061a7571b,0xd03549d4c0086c30,0x12051a8346c9061b,0x37869d3c6864337,0xdb3366b88ecb75e,0xcf5b26e7b2e47b2d,0xcbb337b86f0de1ac,0x794b13a58de1bcc4,0x6b16ff9d1f949d0f,0x86f0d39ff1cec6f0,0xde39b8d9bcfabb3c,0x733b272feda36cd9,0xe1ac6c9cac6b1625,0x3f1ac468d62358b1,0x1a3588d62c42a635,0x8b13138d62358b11,0xa3588d62c4046358,0xb16fbed393b152c5,0x4b152c549c8d8c13,0x8fb8bd4ba6ce3671,0x7627136270f3859c,0x1ce066ffe26fbba6,0xf73799bbd89bacdc,0xfb58c1371b962c4d,0x8ec5bce69b62c5b6,0xec7c9b7d8b79e5ee,0xc58f162dbb36db16,0xf3b79d1111292911,0x1001d5e889494888,0x8089494888941880,0x75292a81281b1d57,0x8fbbc6e7e3aaf1d5,0x625d561c76e38000,0x3abc000003000800,0x48010060009002,0x220200002fa4e4b2,0x73597d270b9380d9,0xc2e4dc3400757800,0x220000252022d04a,0x4442000042000027,0x393a5c8dae4dcf2,0x7039390d9c0e4e53]) = true := by decide +kernel
theorem c392 : R 392 8 (p [0x1108500620f567,0xa788e5311ca623a8,0x190a200a44442196,0x28e9bce23e74bcd6,0xe7f75e39df391f9b,0x97108500606c7427,0x2d480a5c56112002,0x492272405482268,0x432c51d379c47ce2,0x31adcfeebc70fe7d,0x1f372c1b88f74729,0x68e2ac003468709,0x668eee0c8662bdc,0x3668d6efd96e78de,0xa34e1635c8e35b96,0x366c4214012683d1,0xc1e7cf3711ca6038,0xea4058e5307970ea,0x488e2a4804d10050,0xa18d3e1094c451d3,0x79c47ce979adcfee,0xbc707e723f077c00,0x98f2640024,0x49d0832a708109,0x2adb7003c7800419,0x2a0402403098820a,0x860402484c159a56,0x40655d2f35b9e57a,0x9cdce0655c8fd08c,0x35ece346c2204322,0x20d0a844c83693ab,0x868de1a95045666c,0xd6efd96e7d9eb666,0xd937bd9715d96e5c,0x4132343abe2214c4,0x432204715bd22a39,0x4c471e2e21912120,0x2a45411344253117,0x4de6eff1e1ecc0ef,0xb4f1bcf9c8fcdcb2,0x22222663c1b13121,0x22a4477f2866262c,0x84277b2a79321242,0xc86490da26242c50,0x62b32e4980a128b3,0x66b88e29dde2c0ec,0xe666ef8b0378adcb]) = true := by decide +kernel
theorem c400 : R 400 8 (p [0x3efc742752405e,0x8e88884280309d48,0x4889015089a1298,0x8ba6f4de711cd6e7,0xf75e393f391f9b97,0x1036394c72983e9c,0x7471ece00f4741e4,0xc6c1e0c69dce00f0,0xd1b1ca54952f94f7,0x29e52a7b94a982df,0x11e52a798fdfae4b,0xfae0b62e5f6274b6,0x2e1b62dcb0205d26,0x54ba6c09174d817,0x49ba4d4ba4c88122,0x5eceeaf22eaf3ab,0x8152a54a9224636f,0xf636ee4bfae0b909,0xb97dc2ee1b0f5b72,0xe206c7218e130054,0xba6f90c1f3e3a38e,0xc01e8e83d18d8423,0x44c670d1b1ca54d5,0xe3bdc8794c9ee52a,0x5b6fc4794a1e63f7,0xeb92feb82d8b97d8,0x9c8d8b86d8b70fa0,0xfb67d7423e9ba4cf,0x9f11c87afa4e03cb,0x9e3ca0efe876fa43,0xb19d4c69f2e0f8e8,0x368a00f1f0c69efc,0x69eee0f6e85470a8,0x44c62f4a6229b366,0xb88e6b73e6cdd3d4,0xe8671b703b91c3c6,0xdcb88428749c7427,0x5245747444220122,0x2405422684a622e9,0xbd379bbe366f75e3,0x8bf391f9b9710850,0xe9381b09cb522ba0,0xb8ac432203222405,0x482803094c45da7b,0x4f691adcfed3c713,0xe723f372f9238f67,0xd1ca78f5f1d51c56,0x11068d4e5a9ddcdd,0xc95dddddca5b86cd,0x1addf9adcf1bd469,0xcfc6cd1ae471adcb]) = true := by decide +kernel
theorem c408 : R 408 8 (p [0x390ae8534e28,0x4413c240de427c22,0x2116975db73f4f53,0xfbb8af4b72d1a109,0x710361396a171544,0x80812c89d080b483,0x2851451da79fffd1,0xa71adcfeebc7f3ed,0x3cdcb88428030847,0x8e84e5a9017a0b8a,0xc727527040964448,0xa90506610cb1476,0x9ed3da66b73fbaf1,0xfbf9f47cdcb46842,0x1b3420fe22111a18,0xa390769111c83744,0x888284308641a00b,0x374de801f20cecc0,0xef8fd7cfd7e823f3,0x72d11116a22191a8,0x888888888948888b,0x51091291102a2208,0xc3800684d06ef837,0x5c3a84d0715869b2,0xdc788e8421aeaf1a,0x82fe415c209e1138,0x6942141a82348a1,0xbca4690d40fc0d28,0x4283692286f0d1bc,0x8342a1130d4a6224,0xb666cd6efd940dd9,0x9b67ad93f3d9751d,0x96e5c47474754015,0x2817e8e852813407,0xc7475405e8405f40,0x91b0846a01e2b948,0xd1a8038e5aa6ef57,0x721e2b27b94adf3c,0x478aa16dbf31d3a5,0xbbe7ff6ebb1eac4f,0xc6c5d46c5fc7dc37,0x86f0de1ac794b13f,0xd8de62352b7fdc4f,0xca4fefc3786f1fcc,0x6b1e3f78de5a352f,0x2db3c7eb1ac6c8d6,0x364fcec4fc76786b,0x1b3946b16235eb16,0xf38d1a946bd62de7,0x1af58b79c68d4a35,0x8b102f8d7ac5bce3,0x588d62c5b7635ebd]) = true := by decide +kernel
theorem c416 : R 416 8 (p [0x44444,0x44440a8156a25c21,0x1268b511110ca054,0xa08894948815296,0xf90445a95c8500ef,0x671d3d2cd4b003a,0x2dd74a88f4afd74b,0x4710bb71d11116a,0x22222c6a22222222,0x22d4444403a2222d,0x441a88b503800686,0x906ef8375c3a8221,0xc1c561a6cb71c000,0x48d040441800002,0x9080000c080,0x40435806010d202c,0x429a4e2326eb9752,0x43f93a8ecb71ca6a,0x22215444a40a87bb,0xa881c8774439a222,0x5205444378222214,0xa4a403f940a8035e,0xa3d4a435b9440a36,0x4a2219d6e1432024,0x6a9042366cd9addf,0x9add7d3d50c685f7,0x3ba8c426dc74440,0xa815111110080a05,0x40a888888048b502,0xa194328888f59e99,0x440406a2e8322ddf,0xa285ba2dcfa3d68b,0x8ac8bc8c00000000,0x4825a285b2e6249,0x4168000002501204,0x4b89282d00c0a214,0x40486516dfd9a344,0x32d10cc26a04941,0xed16f39351a4941e,0xd16f39011ac49281,0x821944b83c6b1a31,0x36394c729842bc7,0x474212f94c01e81b,0x843e5237888d757,0xa940b8d8e52a794f,0x729ee23ca58b74db,0xa6eb3fae0b62e5f6,0x2e1b62dd362dcb88,0xe8e8e5b0054ba6fa,0x38ac29429c7472d8,0xbd1d0246c20fc69,0x987bc346c72d5377,0x96f729e2aa7b94ad,0x6edf11e2aa798ba0,0xdd06ddf741b75d8f,0x5627fb62e2b62dcb]) = true := by decide +kernel
theorem c424 : R 424 8 (p [0x844c,0xc34eae8a7e661b04,0x4c43508d42261bc3,0x5126dcc546b0de60,0x2346a1decfdfae4b,0xb2e0bb2e5fb2e1bb,0x2dd3b2dc3b3f5000,0x48d00000400000,0x130800c080b480b1,0x8681620220ca18e,0x4fbb26eb97528b19,0x431ecb71ca6a022a,0xc0004a29c0000004,0x8020000000944405,0xa00c80b48908ea64,0x808732d24ebb26eb,0x975271596910db71,0xc9b9e81c08064030,0x80b10000100c802,0x230201904043794d,0x27ff9388c9bae5d4,0xb48d6e394d000123,0x4101680000000060,0x10202d20407a434,0xb1011465a49bbe4,0xdd72ea4e2b2d365b,0x8e5a5000048d0405,0xa0089f0000400400,0x60405a405884340b,0x10100e5a49bbe4dd,0x72ea4e2b2d3660f6,0x5340000280001121,0x2c0a13e4304c1000,0x202c0a00012044,0x140180b0284f9282,0xc032566959bd956e,0xbc5ea563b715b8e5,0x668000091a080b40,0x10000004a0003,0x1016210d02c40435,0x94d27119375c9136,0x4fd72823d96e394d]) = true := by decide +kernel
theorem c432 : R 432 8 (p [0x5050000009,0x13451be4351b649,0x4168235d2a34c280,0x12809012405441,0x6d184b8510ca6df8,0x51a6d985126eb865,0xcc26a05440b6fc1,0xe935b249432d19a4,0x6c9ffc32d19a544,0x18a50294ea53a840,0xa33d18e7549d2205,0x814a948d54a852a,0x94a852a122dbb6e9,0xb74dd668b7705b74,0xdcbedbb70db6ede4,0xe949488949557511,0x100119e954949481,0x5028620544a4a4a0,0x1289494815028600,0x1440406cd38ebbc4,0x59e69cea25d4622b,0x6e3d555232ea8285,0xc128c7aac2670d61,0x128bfaaa0a171186,0xb6b28491e3a78a2b,0xf4b77f8f56dbba8c,0x44f0530000320000,0xc484b0284f901225,0x17e0000040580140,0x48151900622c0a,0x13e4a0848192ba4a,0xb77cab75e2f52b1d,0xb8adc72a8bbcccc3,0x98730489028516e0,0x5b7f9e71167c515f,0x9873048902240b6f,0xf2eb6fe12f8dbfc6,0xdf9d6dff976be36f,0xcab75f1cb74700e0,0x16dfe36ccaed02db,0xf3ae5b6dfb9bc0b6,0xfceb6ed068202d00,0x4000001288003,0x410169011d421a04,0x25011164e8326ef9,0x375cba938acb4d97,0x7d93a0c0000c8000,0x431d5c8480513740,0x4800001010900a00,0xcf4c800d02120b,0x44a25ca0848192ae,0x832af7f2add7d3d4,0xab8ac446efb2ae83]) = true := by decide +kernel
theorem c440 : R 440 8 (p [0xc800031212c0,0xa12e404800001016,0x50000115192c0a1,0x3e40188b0284b928,0x212064ab99cab77c,0xab75e2b90cab8de2,0xb71caa42f3330e61,0xcc12240a14838183,0x8e71207987304890,0x2240c1c72dbf6f5e,0x36ff1b7e75b67e71,0xb7e55baf8e5bc6d9,0xe1a380700b6ff1c9,0x5da0609dc2db302d,0xbf3b542850a15685,0x3214e8140b8547b8,0x55a14c851215e993,0x3742897ab569d5a2,0x48b6df4b6ddbbe8d,0xf6ebb78fab6ddc56,0x23b829c40d8e4b1c,0x96390c015281747f,0xa3ce3a3a11d7ca60,0xf40d84bca468d8e,0x4a9790f721ee43ca,0x58b74dba6eb346db,0x82d8b97d8b86d8b7,0x4d8bc9d111116a22,0x547fa2222221944,0xa88141112910111,0xca223d440a88142,0x1100010261a41d76,0x8d70d21d41c561a,0x446f053444447da2,0x2220540ab51ee108,0xf344a5b8516a2d04,0x73a2219443281502,0x823bd2a80ea01de0,0xce407a5d2951a7a5,0xbbe97aa5715a5d22,0x33829a2222222221,0x906475a3d444a03a,0x88651110ca021944,0xa0401281080b3ba4,0xed1bcee94add73bd,0x4ee9117c14d00004,0x8d0405a008e70000,0x400440060405a404,0x750986a00c0b1010,0xe5a49bbe4dd72ea,0x4e2b2d3660f648e3]) = true := by decide +kernel
theorem c448 : R 448 8 (p [0x6c0d800221aeaf,0x49bf24ae12471c44,0x342128de52346c0d,0x84a37928d1bc846,0xf001110db2dd36e9,0xbaceca45ecfdb2e5,0xfb2e1bb2dd3b2dc3,0x444445a8881526e8,0x8888889488151281,0x11116a22194447a8,0x8151028422522222,0x502200020bc3483a,0xec348373c3a838ac,0x34892db8e8893344,0x444440a815ea4bc3,0x925688b5116a22d4,0xa814124e894b70a,0x522d40a94b708227,0xd12a812a0251a183,0x5057474e96efd16e,0x7d1eb45c57474891,0xdb8e888b51102a48,0xd11111102a222522,0x222194447a88151,0x28722000209c348,0x3aec12261a43a838,0xac34890db8e80002,0x468202d000004000,0x1288080b401810,0x169011d4261a81f0,0x2c4041196926ef93,0x75cba938acb4d96e,0x39247c0028280000,0x4809a291b21a917,0x24a0b41226140000,0x9404809202a20b68,0xc25c2886536fc28d,0x36cc28851af21945,0xb7e4dd70ca0b6833,0x9a815102dbf07a4,0xd6c9250cb45b6640,0x6ca06c32d1ba5441,0x8800250c04a07400,0x8830ef10c048781d,0x222004a0259291,0x82094908602504ac,0x9508252420946810,0x1335fbf5c96d520e,0xd7eb572fc570db56,0xe1a222252555d444,0x400487a525252205,0x4040a89494940251,0x292902a050c02a88,0x80d9a71d778903c,0xd39d44ba8c47edc7]) = true := by decide +kernel
theorem c456 : R 456 8 (p [0x1,0x1102a05440a88880,0x4eaf40a152ae8150,0x2a22220223d43202,0x50ca21940a6411ea,0x2020309741896ef8,0x94a189741d1ea25c,0xe25f77d8d880022,0x1aeaf4adf254e129,0x7c44342128d8084a,0x379806a5e002221b,0x65ba6dd3759d949f,0xd9831d972fd970bd,0x96e9d96e1a222222,0x54ada2222225220,0x544a044444432888,0xf5102a2050844a44,0x44a440003b586907,0x5d86906e78750715,0x86912db71d111111,0x1102a057a9570e4a,0x9a2222d445a81502,0x8253d1296e14a440,0xa94f7c8225502540,0x4a343069d9e8e9d2,0xddfa2dcfa3d68b8a,0xe8e912bb71d116a2,0x2054a5a222222054,0x444a044328888817,0x910000ec60e8f082,0x1824ec1d1e0eef07,0x383a3c4a6f8b400,0x123410168000020,0x9440405a00c,0x80b48808ea130d3,0xaf81620197cb4937,0x7c9bae5d4a23e5a6,0xcb71c928e0001400,0x2404d14a190d4,0x9f92505a093b0000,0x4a024049015105b,0x4612e0194dbf0a34,0x74328b6fc83282,0xda0cc26a05440b6f,0xc1e935b21968b6cc,0x80d93ad865a2e0f2,0xa20c51102a0540a8,0x15111009d5e8142a,0x4bd02a0540a88880,0x88f50ca053375028,0x947a8650ca05328,0x1404a3d44040612e,0x8312ddf1291b12e8,0x3a3d44b8ac49eefb]) = true := by decide +kernel
theorem c464 : R 464 8 (p [0x14347263,0xd382394f74434021,0x11317214042264e0,0x63a9cb5818ef3771,0xe2c1b3b8ade3748d,0x6efd96eb8d7df8d7,0x158dd2344de35316,0x18074000481d,0x4a9872e4c192505a,0x9401281d003a024,0xe9012505a968d60,0x94e8606025012189,0x5b7e401952866135,0x4a0f529211a4941,0xea54bf9011a78707,0xa95cb64946b14444,0x444406421a194432,0x888150ca02219433,0x97744328650ca19,0x401301083f3ae83,0x3b0033a96ba2e833,0xafd73b047135bbec,0x12800025026421,0x81d004bd80064310,0x2504a4840128258,0x4a0948090814216b,0xf61b70db6a9676bf,0x5ac1fe1870c36adc,0x3444444a44443200,0x97b4a44a4a45a808,0x65292892e688955e,0x510c800090083bfe,0x411f20078963c823,0xe3f5cec11c4cedc7,0x222222684bbb0524,0x2c48492e644407a1,0x8988909312162a62,0xa6924d2492b720de,0x4b720ee4953e2b99,0xe0070038add78afd,0x7823b90e2898e2a5,0xbf33333049d4b581,0x429670398963ccc8,0x294ec53a071b7f8d,0xbfc6dfa5c38dbf8b,0x98db36dfa12e9b50,0x38db36dfa57d0a0c,0xceee95b66db302db,0xf8a000009400e874,0x2900000012504000,0x9486a54a40407529,0x2102e42a6091502e,0x6bf7eb92dab82dab,0x97dafd62dd36adc3]) = true := by decide +kernel
theorem c472 : R 472 8 (p [0x222222d4440b,0xef4444444444a44,0xa4440a8940888865,0x1291102a20508442,0x3cf84d074b8422,0xc268750715869149,0xb71d11116a222205,0x40ab6e843f9d1111,0x10ca0540a0888652,0x9102a055b74212ab,0x8d468077804f1e6d,0x2e94ae979add74bd,0x52b8ad2e9147b71d,0x11102a66d1110ca2,0x2d440a8886511110,0x28222265d1102822,0x10011e5cf1e1a423,0x460dcf074b875071,0x5869145c2ed11111,0x11110c83264d0cd6,0x144a4448327510ca,0x252219444a44320d,0x502049dd27688e,0x768973686e77a9d8,0xeb8a1e2168888888,0x6502a2033d9d1111,0xca0544044321510,0x1110110ca050128f,0x420eba0ceb77ceb7,0x5e8f53ae833ae2b1,0x3bbbec68d80261af,0x671b1c4d0c040352,0x801700d4a5c0406a,0x51bc4436cb74dba6,0xf17b2e0bb2e5fb2d,0xd3b2e1bb2dd3b2dc,0x34440a815110ca22,0x33abd02996eda05,0x4328865110110c99,0xba866131e8150c85,0x443208865010c841,0xd7419d6ef9d4c3d1,0x7419dd275c562737,0x7dc40301343abe21,0x4c44331347298e88,0x6082084a0050451c,0xdd3e759f260ecfde,0x6e9f386f9ba7cdc3]) = true := by decide +kernel
theorem c480 : R 480 8 (p [0x155555414ca6,0xef04d26deaa8299c,0x135416b282d15a2a,0xa78cde2ddf9adcfe,0x3d53669af6fbb8de,0x22218a00a6ae3a39,0xa134fd1dcd1c561a,0x18a00c444347374f,0x9ba7cdd3fae0be72,0xff386f9ba7cdc344,0x45a8881535688888,0x8881511129111128,0x1110ca223d440a88,0x14211000108e1a41,0xd760dcf0d21d41c5,0x61a454edc7444444,0x4444320c9a74a444,0xa03a88888865010c,0xa252219040128107,0x749d7ff9dd295b9e,0x77a9dd22a36e3913,0x37118668e2262e42,0x346913773777268d,0xbb980f7267c6b74c,0x6bc5ecb82c6b97c6,0xb86c6b74c6b70c6b,0x74d1111111111684,0x268d111110ca0540,0x85a894948894b7c8,0x222501d403bc19c9,0x74a56efd16e7a5ea,0x95ffe9748a6db8e8,0x88888948156dd440,0x84cfa22225205440,0x812b5110a5252202,0x22d4a445a075116a,0x190ce5219c974a56,0xefcd6e7a5ea974a5,0x7d18a5db8f110004,0x500621defe788e53,0x11ca60b9494014cd,0xb4264c8a00c70010,0x40100222883d1f37,0x4f9d67ceb3fae0be,0x72ff386f9ba7cedf]) = true := by decide +kernel
theorem c488 : R 488 8 (p [0x1111111101909,0x68f5110c81d44444,0x43280865102a2190,0x40128107749d9ed9,0xd7bfa56eb9dea774,0x8b0ddf6086511110,0x10ca233333434343,0x34001330314698d3,0xfff8d3cdcf8eb1a,0x61b86c2599b9a04b,0x43212f92b430982a,0xc9cf686822d0c993,0xe6c8e475f3401888,0x6e9b74e1a70d36e9,0xb74feb82dba6e5f6,0xe9b74c57edc30000,0x3ac45480e800,0x1151d20a3b840,0x801d222c022a44,0x145c54816a1d285b,0xbf15b9e87aa1d325,0xb8e853a688865139,0xe888088888889480,0x88815101803483ff,0xc348373c348750d2,0x2b36e39111117430,0x12c53049396444d0,0x45888989809629e2,0xc5c4c5dcc04949d4,0xe3b1fbf5d67f5c16,0xc5c06c5c36c7eb16,0xe1a222054444440a,0x49cb440a8815128,0x28094440a88f5128,0x2b90244040e02c4e,0x1a6dc4cd12dcf12d,0xdf13d52b8dc4cd15,0x7b71c0000002830e,0xc1282c0327538e09,0xc30000a0a282c032,0x14144058141415,0xc05815cb788f6729,0x43350b77e6b73d0f,0x5429bf62e37422ab]) = true := by decide +kernel
theorem c496 : R 496 8 (p [0x9e782424444,0x200464f19171eef4,0xbaed3bedcfd3d5c5,0x7a5ca6910fe72280,0x3088c45108b50116,0xa022d8240a500403,0x8838af200111441e,0xdfb4f3a5f93b735b,0x9fdd79c57da79ca6,0x81502a2222222013,0xa4d16a0543281404,0xa0540a1511101111,0x10111010184ba0c4,0xba0c4ba0c4ba0cef,0x512e2b165bbee200,0x8a1d27d01ca60b9,0x4846744431100104,0x1d002228efbceb3e,0x7598d705f397f9c3,0x7cdd3e6e180009e0,0x405a000080800000,0x250100181080b10b,0x80b1013ae5349bbe,0x4dd72ea4e2b2d235,0xb8e53502a0544444,0x44402749a0540a86,0x50281d40a888142a,0x2022222022202030,0x9d225efe25efe25b,0xae774897158b1ddf,0x71100450e931b1c1,0x27a21988980820e,0x8441147374f9ba7c,0xdd31ae0be6e9f386,0xf9ba7cdc38808662,0x802363a3a20a0a02,0x398a00c014434737,0x4f9d67ceb31ae0be,0x72ff385f9ba7cdc3]) = true := by decide +kernel
theorem c504 : R 504 8 (p [0x4484442e8,0x222006e22d3a5d76,0xdcfd3d5c57a5b86a,0x131b09e77f380112,0x15dd2711dc9cf2e4,0xe59266c212f6094b,0x20491a43d14e3541,0xf0a0be5018d4fb97,0x124f7a7ac6c0011,0x11f3dba6dd36e9bc,0x3feb9adba6dd36e9,0xb97dc2ee1b6e9b74,0xc5eedc3444328a0f,0x44444440a8894880,0x888808889ff440a8,0xc07cb0d20ebb0ea,0xdcf0d20fd70d22e,0xb6e3a22222222219,0x6505a19444440a8,0x1501112912a80ea2,0x521940a8641004c0,0x41f1cee93b0033bd,0x68b73cebf5cee917,0x3b71d11140e8a034,0x4444447a88888089,0x48808889ff440a80,0x9e303e1869075d82,0x7ec1b9e1a43a8691,0x71b71d1111111111,0xe8727dd16a194444,0x45a8089974a444aa,0x4235128cf940a8f,0x41010a00d3dfd1d3,0xa5d77453e745b9f4,0x7ad1d22df6e3a222,0xd4440a9ef447a888,0x8888f5111116a221,0x94447a1088651111,0x2822000213c3483,0xaec348373c3a838a,0xc348b6db8e889481,0x42dd444444024f5a,0x50572815102a3d44,0x32808152902d7947,0xa948650286101443,0x2815028094440406,0x13a44baec4e912dc,0xfd3d44bf3c5aedc7]) = true := by decide +kernel
theorem c512 : R 512 8 (p [0x1100045,0x588a06f7473428,0x6cb809401e800208,0x4a004451cdd3e78b,0xf374ecb82f9cbfce,0x1be6e9f370e06801,0x10d749a84c6c7110,0x100d4b0346c285c,0x38e8d2e02435d5e3,0x60008886d9fbf5c9,0x765c1767ed972fd9,0x70dd96e9d96e1800,0x2502802a400000,0x4f410002504a1c0,0x948080ea52e92a6a,0x921024205c85ab74,0xdba6eb36ae0b6ae5,0xf6ae1b62e036adc3,0x4a050054800,0x9e820004a074,0x12f02520203a9490,0x8172153049081721,0x6add36e9bacdab82,0xdab97dab86d8b74d,0xab70d1102a79d111,0x11102a2225222225,0x22219444503a205,0x440a10880007db0d,0x20fbb06e78690ea0,0xf530d23076e3a222,0x222220540ab6e843,0xf9d111110ca0540a,0x8894948b502a52d,0xba08ab44aa03a807,0x78338fae95d5695f,0x7735b9e97aa57a9a,0x57558c0db8e8888b,0x50ae8888888b5111,0xca2222050444328,0x88f510ca20508440,0x42986907bf8373,0xc34875071586917f,0xbbed02a2220540a1,0x6ea222013a4d0285,0x45a88650102a2194,0x40a02510ca194328,0x140490144040612e,0x8312f7f12dcf12e8,0x3d3d44b8ac5f6efb]) = true := by decide +kernel
theorem c520 : R 520 8 (p [0x6666030d09580,0xc2166517b0d6812c,0x618ac34340964b0,0x5a1808d515b1d1a,0xd03610c118431b7e,0xfd725ed705b74dc0,0x7b544fb5c2fb5b86,0x888864ca8cd11111,0x1945e8f5116a054,0x5a81410ca2220544,0xa0c05129121004c,0x641d7479d8219d6,0xebba3ddde7544675,0xd4634b7c5a22220d,0x447a888888888888,0x88948815110280d0,0xe009a0ddf06eb875,0x9a0a1f0703d96e3,0xa22222252057b751,0x394568888948151,0x168222054a4a7be5,0x2a02220504a88b5,0xc860d520946d1d3,0xa5bbf45baf47ad1d,0x345c563476e38912,0x244b76ce893a24ac,0x9513958226e89511,0x8950f893a2789512,0x56089ba7449dc224,0xac572d958225b674,0x44ed33795727d1f2,0x55bf7b4ee1c3b5b7,0xe75bb664c9933856,0x995a6569972d9d32,0x67099cc5a6569903,0x8dbfca670ad72df9,0x3205cb6670e5cb97,0x281c5ab4eb96dcb6,0x5cb6b5cb6000000,0x1818004484b02830,0x3300088b02b3c80,0x606006305120158,0x40581402404901,0x242580608567921a,0x580f58285444445a,0x888161de88888889,0x4888894088865111,0x2a20508440003ef,0x84e6c1c460dcf09a,0x1d41c561a463edc7]) = true := by decide +kernel
theorem c528 : R 528 8 (p [0xaaaaaa0a6,0x54df8254d7586aa8,0x299caaa7216bce51,0x5531d1d533f19bc5,0xc46dbf6ebf1529c1,0x5e15e3536e391111,0x13330522ad858560,0x91522266626c2a22,0x6262a6c2ae2a854c,0x645455a184c4992e,0x6792e238add792e4,0x3db0af9234f92a5f,0xccccc738e449d025,0x54b6060e39ce399c,0x71c893a0700f1c73,0x8e72089c038060e3,0x6cd2f152ba94f1b6,0x725c879c50962c0f,0x14ae5be2a4f03c64,0xcd44443288948150,0x2a03494328889481,0x5102822225252054,0x6328f529121004c,0x1101307618e75f76,0x75baf0c77219d51f,0x9d981ed6e3800009,0x1a080f4000010000,0x4820040202d0021,0xa05880823202c429,0xa4ddf26eb9752d24,0xe2bb2dc729a88888,0x8835111111111111,0x11111104689488f5,0x211116a252242070,0x4d06ef8375c1496,0x1a414760ea3b2dc7,0x4444328894815101,0xa4a194444a40a881,0x41111292902a0319,0x4435a52291d21004,0xc1101307669d7119,0xd6eba90dc867546e,0x763a7b5b8e444454,0x8889a36b15212554,0x7ec0484915222220,0x2c4c5484b0121244,0x414a08956024248b,0x898a928ecaa8dd8a,0x96365e62a66e91d2,0xc0bd148e91d3addb]) = true := by decide +kernel
theorem c536 : R 536 8 (p [0x1111012,0xa414899a2b012c0,0x3c58096101220241,0x4898980963012c20,0xa59489b00b012c24,0x4d9058ca4058099b,0xa5807896056b2c04,0x9496c048e8154bb0,0x188a4244b83c0000,0xe8601d0c2803a00,0x74300e8614100600,0x901202480838ea96,0xdb81d22a07791260,0x748a81d2e43f50b9,0x2dab82d0aa4d0b74,0xdc2ee1b42dc3cccc,0xc738e449d0255526,0x60e39ce399c71c8,0x93a0700f1c738e72,0x89c038060e36cd2,0xa23f1b6725c1f9c7,0x1cb94259703c52b9,0x6f8aa3c0f192e130,0x12341016800,0x2000000094000,0x621a05880a4721a0,0x588086b29a4e2326,0xeb92a0c9fae5057b,0x2dc729a000180000,0xa8b2242581598430,0x80b02803001,0x956349021a580a8,0x703340b88c0b75c0,0xa9fe0af0af8adc70,0x3348888090520a44,0xcd15809601e2c04b,0x80910120a44c4c0,0x4b180961052ca44d,0x8058096101541a9f,0xc82c65202d658092,0x90d8091d02a7b603,0x1148489d39998771,0x81c838770081038,0x244814a0714e6a6b,0x3a54ea12357ed572,0x5b7edc16a5b701c7,0x3e32f55b86888888,0x9486502a055aa770,0x8539a2d4444a4328,0x15028222194a4a40,0xa94b7c8225572140,0x3bc58f013c74f4b3,0x52c00e8b75d2a95d,0x2bf5d2c15c6aedc7]) = true := by decide +kernel
theorem c544 : R 544 8 (p [0x10,0xa2f6085444840,0x890081280000890,0xa8680d69ace2366e,0xbb2a8d9c8765c6ed,0x2369a8003410168,0x200022040202,0xd002002c405a0853,0x49bbe4dd72ea5a49,0xc5765b8e53500008,0x1028010800020022,0x2050031016205,0x214d26ef9375c9c,0x865a49c56d02329a,0x240001880900,0x90420074000008a8,0x82801888284b9282,0x3255cce56226568,0x4f27a9571b918119,0x56e7911101222266,0x8ac04b00f1602584,0x488889898096301,0x2c030482812228ad,0x804b0094528202c0,0x4b00f12c0adcc048,0xeb0123a0553ec060,0x8b0103a48888a911,0x133456025855b7ec,0x484915222226260,0x2425809092adfb22,0x8a41509364521254,0x8a098096156dfb15,0x2c6e62a474b02c45,0x23ac54ab6ed00000,0x48d0405a0000008,0x2510000003,0x18101690d02c407a,0x4340b1010465349c,0x464dd7278f938ac9,0xc0f65b8e53400002,0x80002a6c89096056,0x610c00000202c0a0,0xc00425414031a48,0x160566121a580867,0x3340b88c0b75c0f,0x5703b8de2b71c0cd]) = true := by decide +kernel
theorem c552 : R 552 8 (p [0x555561aaaa0,0xa85577994ab7e2ab,0x3aaaaa03405b7f4d,0xbfa6dff9a8b5840b,0x6feb0d36fe80d36f,0xc0b6fe9b7e1769d6,0xd9b6cc0c5cccc6ed,0xe60912050aabc0c1,0xc72dbf6f5e2aaf33,0x48902aa703071cb,0x6fdbd7987722e396,0xf1b66e5ba380700b,0x6ff3cb5da75cb6db,0xf00005a000002432,0x1a291d0320740000,0x48092023a064eb,0x7ec02281d7a04543,0x16e126c5ae5b032b,0x40080864314506a4,0x540e971105a7622a,0xde28000002468202,0xd000040000c44080,0x405a004340b10168,0x214d26ef9375cba9,0x692715d96e394d0a,0x142855a64c85ba04,0x2dd0a1569932140e,0x22af048503904ead,0x3a75466db7755b6d,0xe33eeabeaeab7a9b,0x6ddb8f55b9e44441,0x40dd22662424c459,0x880b1601226662a0,0xac58060a29c98988,0xe8182d0d0a2f23f4,0x8b92c8b82dba6e03,0x70bb86c8b70c8b73,0xd088890911011021,0x11d666028bd9301,0x23a435beb417d9c,0x16ce036fb65c36cd,0xc36fa01800000044,0x84830030030008a8,0x828018082b3c8090,0x224241598486903d,0x3340c59c0f50335,0xc0ee2b8adc702dcf]) = true := by decide +kernel
theorem c560 : R 560 8 (p [0x1818181,0x98b1300002258796,0x506606000902012,0x58158e4303028486,0x1150c0ac0c0c0120,0x248092c2c2b212e0,0x405814501545806,0x733330ac1d607982,0x448157fabec0e62b,0xaf04ab7c48112acf,0x38e557edebcc6df,0x89f2240abdd5e793,0xf36eba4ef00e01cf,0x254b36770e102aab,0x3a00014001818004,0x4aef2c0a0cc57580,0x660010160567900a,0xc0ca6df85501060,0x5500101605009012,0x40415ce580608567,0x92b2154580840002,0x800000486132b8c8,0x4805012255be0000,0x270808480512ddb0,0xa0aa00135e43081,0x6805a00012184042,0x40297005a202cadb,0xb9848482d22225,0xa4444cd158096016,0xdfb012c20244444c,0x24ab012c03048809,0x50a4c4b58096016,0xdf9605226260258c,0x4b1b98091d02dbf,0x2c0ac048eb010304,0x8489ba1818000064,0x895ae5801404,0x8956986060601d01,0x24240b6fc284b901,0x22559e0000025849,0x52121425c805019a,0x223201680180b48,0x51401932caa70321,0x8181818018000044,0xacb2c0a0cc563860,0x6060090124040486,0x62afc30303004809,0x202024b00c100a0c,0xa020c0aa00202c0a,0x2803385806733338,0xe60912050ab0c0c1,0xc738abfccc122408,0x9cc6df9d6dfb93f0,0xae36ff1b66dbfa38,0x700b6ff3c95da75,0xcb6dbf02dbf3adfb]) = true := by decide +kernel
theorem c568 : R 568 8 (p [0x889a921224,0x244cccd49292ced0,0xaccc9092c9c88999,0x899a93fedabfec9a,0x93568a4d489ac358,0xac4d4a8b56fbd926,0x266a545a222b56fb,0xb3566a1818181801,0x8000044b3b2c0a0c,0xc591860606009012,0x40404960182158fc,0x30cc563860606009,0x12404966e158e40,0x3028481060560010,0x16051405516019cc,0xcce3982448142b33,0x3071ce2c8f33048,0x902b2fc7e1b6fdbd,0x799c4ee1727e15c6,0xdfe36cdb7f4700e0,0x16dfe36ccaed3b87,0x816df9d6fd80060,0x600662cac0000896,0x4e5814198b230c0c,0x12041858158fc3,0xc0c22a180180240,0x8963e15909700202,0xc0a280338e132c03,0x2444454888a1a2b0,0x12c2adbf62a4248a,0x9111131301212c54,0x84957e191452ca84,0x99b22b96d8a96156,0xdf9092a450cc04b0,0xab6fda29356e22c5,0x48e91dcb1156b6fc,0x8e91d3b543316361,0x81818024049010c2,0xc03042b1c8660056,0x6100002279796050,0x6000001016056390,0xa0aa02032154004,0x58145015458064b,0xb0b08ce612c2c63,0xad2590816df96639,0x26a4f2f26a4650b7,0x6c9a92168ad2590c,0x560316a9621824af,0xf222666260258860,0x9121832b4988c925,0x32349899091d6881,0x26590b016af2f6a8,0x5bb6d50c5931562e,0x860ac3d5f6855de8,0x55c7262ab5e2b7ed,0x59705586ffb6ad55,0x77b5cb6de76b15ab,0x96dab7edcb693f6b,0x15ac56e9b5fb176e,0xd727b96e2aabe2d5]) = true := by decide +kernel
theorem c576 : R 576 8 (p [0x4800031212c0,0xa12e404800001016,0x50000115092c0a1,0x3e41083114092120,0x64ab99cac7ecab75,0xe2adccac2be2b71c,0xaad9c8888a911143,0x4562a424aadbd8ac,0x95b590922a44444c,0x4c5484b152124444,0xccd4ab1521254bc6,0xc564b78c84914331,0x526a556ced14ce92,0x12dc558a91d62a47,0x622ad6df8912244b,0x76daa13a262a15b1,0x9582b5f717897225,0x6b6256ae24e892a2,0x4ac112e4eb53a24a,0xb56d9b96cac16f18,0x96d9a51dac56b15b,0x7eb53d225c95dae4,0xf2adb73b862b6fdb,0x7e00007400008816,0x9e7569600b4712b4,0x3000222004a96a83,0x25220409412a5020,0x84a0409499ab74db,0xa6eb36b0636aabb6,0xadd38ae176af274a,0x4a44a444444005a7,0xa525252520540a18,0x949488948150102a,0x20222020363a3f20,0x878e8fc55be3bbc4,0xba8c6cef8baaaaaa,0xa170ead2eb0d550,0x50b866a84d2daca1,0x325b7ee8f747c29d,0xb7eab36dfbbbdc9e,0xea31b1c14d292911,0x1111100168e94949,0x4948152831292912,0x9091291102802520,0x2503669c75de42cf,0x34e6912e371afc72,0xeaaaaa8285c12b43,0xac34670d15aaa0a1,0x7167eb70d65613a4,0x78e9e30b3d2ddfe3,0x19b6dbb8dc6b7053]) = true := by decide +kernel
theorem c584 : R 584 8 (p [0x4444444a4aa7,0x28800b834a444a44,0x444a4a4aa728808,0x8808815028601d01,0xb9371bbf8dcfceb9,0x368b8ac6eedc7444,0x4044a444a444a44a,0x44444440444440a8,0x8488001a41c460e9,0x706eb8750d20e2b2,0x7298000090000624,0x2581425c80900000,0x22425801400a81d0,0x22a12581427c8031,0x1605097250048481,0x92ae672addf2b04b,0x8bd4ab8de2b71caa,0xdfc0004809001200,0xc4d4b0ab7cc280,0x4895bf8090120000,0x40580141a83522a,0x54d5c9092b5401a8,0x93a454d5b66424a,0xb6ec280188b02b6c,0xc28a00909032d864,0x8888c913312ddc88,0x9998980961131312,0x532c0492a1aa3498,0x92b2123a860b4096,0x431262fdfae4b8ae,0xb8ae03db0178a37,0x38ab630000320000,0xc484048000010160,0x50000224a64b028,0x4f900622c0a12e4a,0x490903255d0655e,0xfe55baf15c0655c3,0x715b8e556de00006,0x44adec0001896ee4,0x2410801d0201241,0x42400008a8c90051,0x37401888284b928a,0x203255d1e5608655,0xbaee8f7779571b8d,0xadb8e556b6800408,0x1400840010011010,0x28102800880b1028,0x10a69377c9bae5d,0x4a69447d9b8e4b57]) = true := by decide +kernel
theorem c592 : R 592 8 (p [0x1111011012225cf,0x9011311031321022,0x206faceb36571b7,0xd6701c385dbeb370,0xd11102a22222012e,0x7d10281d444440a8,0x9404888150102009,0x73625d1e255be261,0x4e25dde75d4625d1,0xe38b7c5800200000,0x90005cda21100020,0x1940a02c00403280,0x408888c45349bbe4,0xadb29a5d4972f11d,0xb27c9800000002e4,0xc030021ce000c401,0x8000b8b202002000,0x202fa4e4b272592b,0x5cbe9380d9c2e4ed,0xf444a4a440a88880,0xb934a0ae5290285,0x5c3a2222050c440b,0x4e52929290ca0501,0x21888650ca000544,0x240613344ba5c4ae,0x3c4c22f4f512e371,0xc3b71d11292912aa,0xea22200439d2a9ca,0x5252222202252500,0x90a44a40a8005510,0x901b26e3a5f15a79,0x373a897518e0db8e,0x8888894888800b8b,0x4aa5c3a252219444,0xa012088880088480,0xd8e8fca19e2b3f21,0xef8eef130df1bfb9,0x4c00001280250c2e,0x5c186171000,0x254a02412a5aa352,0x8100d04a48406a90,0x4a4840e90d6add36,0xe9bc5dab82dab97d,0xab74dc2ee1b6adc3]) = true := by decide +kernel
theorem c600 : R 600 8 (p [0x2f3c000,0xaefe25e00440bc7,0xc05d7812e7c8817,0x16002496ee000949,0x910154a5810133a,0x9dd4eea7809ac9d5,0xf6ea7753ba9dfbee,0x1770b8e9de068888,0x8954bcb4444005e3,0xa2500944a440a800,0xbc344a40a800bb74,0x40406c747e2c8f1d,0x1f8e8fc777897518,0xe6df16800bbf0002,0xa000881404008015,0xa911080088089,0xd1e5043257b92eec,0x9d1e4eef686f9394,0xc000000095897801,0x1101505db8050001,0x1109000a06e80010,0x1320014c64b80809,0xa4ba3e4c3dd63eaf,0x39304b747bbbe4c3,0x7e4b94c000000176,0x6000baf0000005c1,0x80092000004a0404,0x4405f4a0be4aef2f,0xa4e032fb65c2e4dc,0x34444444a4a44005,0xd9a5222552525539,0x440044a4a4aa7288,0x888088152831280,0x6e4dc6efe373f3ae,0x4da2e2b1c9b71d11,0x1291111100175e89,0x49494085112a912a,0xbca2002202205404,0x5d58763a3f15d790,0xa7c777e3a3d2b81c,0x71ef8b44444044a4,0x445d5a22222e9d12,0x9108111291101111,0x100268377c15ce13,0x417461d41d465023]) = true := by decide +kernel
theorem c608 : R 608 8 (p [0x88888894954e5,0x10017be948954880,0x89494954e510111,0x1102a050c05ed80,0xdc9b8ddfc6e7e75c,0x9b45c563b76e3850,0x6000000111060653,0x90a0a0a632454300,0x89096010059f90,0x10253c080980cd02,0xbd702e9702dcfd3d,0x5c0ee3702e53444a,0x4a4a4a444400757a,0x55394a4a4a444404,0x4a4a012949494941,0x404a522020363aaf,0x1f778b13c9b9d44b,0xaac766dc70000000,0x7578060000100010,0x11000111017d2,0x72592c3cbe97d270,0x1b385c9b8600800e,0xaf00000c04400040,0xa81400045401281,0x29110800080809cc,0xe4e97258592f4ca6,0x97567519394d1111,0x11100177e9494948,0x815012912804a252,0x520540a180551010,0x1b1d1f8fbbc583e3,0xa3f1dde25d563af7,0xc5d55555050b8062,0x5f4bcbaaa0a1702d,0x5095bdd2daca1245,0xb6eeab6dbbeed656,0xb03755bbbdb6eeab,0x1d5be2d101291000,0xa22100000000100,0x2202000200202027,0x4793a3ca0864aff2,0x74793bbda1be4f03]) = true := by decide +kernel
theorem c616 : R 616 8 (p [0x3a9400,0x890860602f3c0008,0x8803012a5aa09404,0x9212424843001808,0x128d020266bf7eb9,0x2daafbdab82dab80,0xe2b85dab70c00000,0x300178e000444,0x4000beb000222,0x202fa518b259d,0x97d2fa4e03670b93,0x70d111112aaea222,0x2fad292929102a,0x25225009444a40a,0x8005510101b1d1f9,0x43c563e3a3f1dde,0x25d463bb7c5a0000,0x20520060002f0c8,0x810282502522221,0x160001014d274,0xb92f9c966e534bab,0x3a8c9ca618181818,0x4418180bb30c,0x2025840430303017,0x602480921202180,0xb4720204ad81013,0x1fa0631607e8173,0x5b74dc06e1770d81,0x6e181d0c00001200,0x440940e9210c05e3,0x8001110000963a54,0x80ef0101321fa856,0x67f7ea1fa85c0725,0xc2e85b8680000008,0x1412812911108000,0x908002f0c8080080,0xa692f8c965e4e972,0x9a5d59d464e53ccc,0xc4b884ae62f7ce81,0x2a07049d5a1813a0,0x712a6950a54325bf,0x7f7efd6fdb9adba6,0xe0370bb86dbf6dc3]) = true := by decide +kernel
theorem c624 : R 624 8 (p [0x1,0x1111111334960258,0x5b7ec04b0809111,0x1360160258060905,0x244405898096160,0x128a4c405809601e,0x25815b98091d6025,0xb40b01d80c116020,0x6090913773333304,0x89025586e060e39c,0xe399824481cc7307,0x4e36fc0e636cf8a,0x56dfe01ce38e5ca1,0xda0609d72df160f8,0x1e325bf664c9932b,0x56adc266ead70999,0x7099d92c3332c2f3,0x2f56adc266ead615,0x99709ed5ab4cadba,0x65b66b5c1e65b667,0x4cbd6f3b6cccb97a,0x97f6d9a57ccf9a2f,0x4cee9584fb5b7694,0xbffb4b3f99999824,0x4812ac2303c730e7,0x1ccc12240e01e398,0x78b07f1b670704e3,0x6fc0e636cf8a56df,0xe01ce39e5b668768,0x1e3257e7870f9f3e,0x70b84dc27c5836c1,0x7609b03f0f9c2c0b,0x709b01f0b6cf0b83,0xdb66a9f6d9a5fd2b,0xfe5b7fe4ce6c035f,0xfe66666091204aaf,0xec0c1c73c5bd79c7,0x330489038060e39e,0x2debcc1380731b67,0xc52b6ff00e71cf3c,0x50ed0304eb96f8af,0xdd99999a2204b158,0x2d2608b01692ccd,0x11025b21a08b0192,0xdfb69245a1a2c016,0xc86c66b246c56802,0xd925cc3649e2c864,0xc21edb1d047b6c95,0xf9c4903051112912,0xaaea222003abd292,0x929111101112804a,0x2252054002a88080,0xd9367c711e2c6f26,0xe3bbc4ba8c77ef8b]) = true := by decide +kernel
theorem c632 : R 632 8 (p [0x19999982,0x44812ac7f03071ce,0x71ccc12240e01838,0xe78baff38c1c138d,0xbf0398db3e295b7f,0x80738e79e28769d7,0x2df136581e326ab3,0x3333444096930058,0xac963dc4962ad259,0x9a221a00b644962b,0x26356d948b434586,0xc802d8cd648d8ad0,0xd9278c016c93c590,0xe58e843db624f6d9,0x2c6f892078c49893,0x26ad5561ac355541,0x42e0963bd61c2c73,0xac3586aa8285ca33,0x85cb6deb2ac6fac3,0x585c85a6d9e52d6d,0x9d65613b14b0b0b0,0xb0b0b192b4962a07,0x89615824548a9212,0x424848ab49692c56,0x4b019354b0ac122a,0x444ccc4c04b0ac12,0xa049890b11252bc,0x84988a9605686031,0x24ab06d8ab012a55,0xaa142562c992c6b2,0xb058c6c532a84ab1,0x1e4c92b25bf6560b,0xde5ded5c1edf72b,0x15ac18e2b56add37,0x5a60d2ce864a133,0xda16dfb83e2ed935,0x76b0cd846c1792bf,0xb935400303030331,0x8ce000044c632c0a,0xcc0c00120418581,0x58e42b0300486101,0xc0ac0c0c0120248,0x9317c2b18b61804,0x1815450580671826,0x58c0733318af9824,0x4812ac530398dbfc,0x12c4312073881c73,0xc5bd790704897278,0x1627e312f8a54b1e,0x1ce38e5ca12d181,0x3ac2fe2c0f03c648,0x90c2662,0x390900a0244b10c0,0x4e1010900a25b,0xb6142400048090c1,0x2dbf2000a2430004,0x86100900b45c4241,0x689615901661f909,0x30402e30ec84c11]) = true := by decide +kernel
theorem c640 : R 640 8 (p [0x11111331d0,0x800b08898810a889,0x899081b10a889998,0x99860d8046bb242,0x42a066733b388da,0x116d359c870e3761,0xe5b325c888997e44,0xccc148ab1152424c,0xcb76622ac5454899,0x98a989977c973262,0xa2ac5455cb43432b,0xe4e992ebbd2dd792,0xe43703b8de48f1e4,0xb24d89180980b332,0xdd88118901098918,0x118284310361132c,0xe26c377e1baf0e43,0xe71bc4d81e1c323d,0x999a222980c34349,0x6657b74453058686,0x868a6a8686e5a86e,0xb572568e9305608c,0x98db366b77f6b75,0xf4b90f6b2af6b91f,0x6b72d99999a2224b,0x49892c564b29e24e,0xd651b15692ccd110,0xd1258ac4962acd0d,0xcd622b3588acd46,0xc5686432624b2192,0xa5f893966b218e88,0xbdb7b6b358932789,0x52a850a12b264c97,0x99564fc982c9b71,0x79582c9764995425,0x591f264959304ab9,0x6a562b58ad5b6716,0xb56d9a62d2de864,0xa1f267f93c591685,0xcc5dbb5b6ed590f2,0x78f12222a4548889,0x998a90922a559064,0x548a911333131521,0x2565df0576b1fc8a,0xb4922a4540b13562,0x2a255ba7cd4988a9,0x1d2ade36862b114a,0xb1dd8ab15cccccc1,0x22409564181838e7,0x38e66091207330f1,0x6f5e71838271b7e0,0x731b67c52b6ff00e,0x71cf3c50ed0304eb,0x96f8b1cc0f192dfb]) = true := by decide +kernel
theorem c648 : R 648 8 (p [0x8000,0x240019b6880000c,0xd740a08120400088,0x8808148c05349bb,0xe4c3f281d9466c99,0xa70e3727c9800090,0xc0000220c13c4300,0x480011101150c013,0x8409482128100926,0x2bf4ab92cab1fdaf,0xd2add38ae172adc3,0x1218000044424,0x48609e218024000,0x88818491820248a8,0x6009c204a4109408,0x493157a79586b95,0x63db57a795863c58,0xb1956e1911111333,0x522ad8585789152,0x226662a6c2a2024c,0x4858a9b0ab909315,0x156c2a2ae5a184c4,0x992e6792ddf8b1ff,0x92e43dae37923e79,0x2ccf2222226660a4,0x55b0b0ac122a444c,0xcc4d8544549890b1,0x53615721262a2ad8,0x5455cb4496131264,0xb99e4b77e2b75e4c,0x6f6b8de48f8e4b3,0x2c888a9152222666,0xa455b24f1212454,0xab33c8a915222666,0x26c2a82bb5996455,0xa4951572c564d522,0xa0589ab153615735,0x262a2b85b32b6fca,0x9a20e9516cc22222,0x26622a444ccc4c04,0xb08989892b0124bc,0x84988e9562a474ac,0x1686431264fd92e4,0xb8ae0b92e03dae1b,0x923df92c9f222222,0x6662a4548a911333,0x13012c2262624ac0,0x492f212623a558a9,0x1d2b05a190c4992f,0x4f930d78add792e4,0x3db163923d792ca7]) = true := by decide +kernel
theorem c656 : R 656 8 (p [0x8894,0x94948888800eaf4a,0xa729494888880894,0x65ca51331d292a91,0x283112901281b1d5,0x78fbbc633e4dc755,0x897a98fddb8e0000,0xeaf00c0000200,0x6c02000202000222,0x2fa4e4b263197,0xd2fa4dd3670d9370,0xc01001d5e0018088,0x6bb40a06c002,0x6618025222210000,0x10900273393a5c98,0xbe4ceb27af9406d9,0xc6e4e53444444440,0x673a52525220540,0x4a4a4a265fa25222,0x50c04a404a06cd3,0x8fbbc62be69cd225,0xea63f38e58000900,0x67380110090c03a,0x4cdf22012c24049,0x1500c0224241097b,0x20124c55ba655e1,0xe558a6dd36e9956e,0x9b85dc3655e4e800,0xce70000440a02000,0x65da00015222101,0x109002d24ebb262,0x79338cb49513d9c6,0xe4e5322202202444,0xcdf20081244c0408,0x4b11111012502022,0x6faceb36623b7d6,0x6e9c386dbeb370d1,0x1102a2222201337d,0x2902a0540accb744,0x4440b48941708125,0x22054040a1004cdb,0x13a44b10c4b77c4e,0x93ae3713a47d71cb]) = true := by decide +kernel
theorem c664 : R 664 8 (p [0xb0888898988,0x80e4122c28260204,0x880941301124c4c4,0xc509932686622e17,0x2318b2318b92e0b7,0xbb80c8b85c8bb7c,0x3000003,0x4801d26202020,0x2fa505f27059380c,0xbe97db2e1b26e180,0x250c0022000c0,0xc0022200c04a0095,0x9281002503a48430,0x6a5020266ae17fae,0x4b6ae0b6ae176ae0,0x38ae176adc3000a0,0xc130401280092221,0x2024282804800111,0x50505051192424,0x5430008082128100,0x9262ae672addf2ac,0xf36add72ae438ae3,0x72adc300004a0024,0x8830300480011100,0x602503a024909212,0x2a18004041094080,0x49315fa55c96559d,0xed5c1655c0715c36,0x55b8618181818000,0x441818074308091,0x5202181818074049,0x120240430008169,0xe4100404c07e8182,0xf81fa05cd655c06e,0x1770d816e18090c0,0x22613278809,0x22a1802400088800,0x4e101d2083a04024,0x98afd2ac832bf50f,0xd2add392e1b2adc3,0xcccc3b884ae61d12,0x4a81c4a240a55a5,0x81c5274a9d4325bf,0x7f7efd6fdb9adbee,0xe0370bb86dbf6dc3]) = true := by decide +kernel
theorem c672 : R 672 8 (p [0x91224,0x49d127449522d0b2,0xb044dd122529d3b8,0x449522db72b044dd,0x3a24e896d9951256,0x897295ffe2509a0,0xcab6dd2f92ae0f52,0x770e15304eb76d11,0x2902a2050b751110,0xa1ce9415ca0540a,0x88888088d074a012,0x40510ca053204551,0x190184cd12e9712d,0x313374f512ea320,0x3b71c00000300e86,0x14033fc00300e861,0x410000090124041c,0xa4080e929e424540,0xe97216e9a178bfd7,0x5a1701a16e9b170,0xda179fb333434301,0x842d8ccfb6e68602,0x2600b611830d0d0d,0x592c37296e53c7,0x63a208c21812a5c2,0xea5d67f5c16c5c06,0xa602ea5c2ea5dbe0,0x180181800441818,0xcff0667d9000920,0x5c59010002242404,0x13360404c07e818a,0x78173581fadd3701,0xb85dc3605dbe8889,0x4894888800cff44a,0x44aa44a042889489,0x48800865012902a0,0x2507669c6e7e377f,0x1c879a52b8ac8070,0xbb44443288881510,0x199f688b510ca251,0x903a8888814ca205,0x32e130645a881501,0x20c84093ae073ad,0xcf3addf4af1f3ae3,0x73ae071ffb71d111,0x1111110090a050ae,0x13440a888814ca25,0x2220092443281500,0x9132e8c80c844b81,0xc4d17c4b3dc4b73d,0xc0ef1f12fcf8ae53]) = true := by decide +kernel
theorem c680 : R 680 8 (p [0x1104c436,0xa00f41414041314,0x1344269c9a39ba7c,0xe4be6e98d705f397,0xf9ba7ce17e6e1891,0x2244a53a74491035,0x4ac16fbb8bc4b912,0x2529d3a24a8172db,0x72b05bb625c9d2a7,0x4495025608972953,0xa6950a143c44b92a,0xa5b6e55b6e770918,0x2ddb022222020418,0xf4b0222268791111,0x3333131273dbeb39,0x2d9c96ce6b6fadd3,0x701b385d9b86888b,0x511e968888894888,0x8815112901110ca2,0x5220544084044040,0xd20ebb06e78690ea,0x1a41c5640f6e3844,0x31007014343ca23a,0x18a220893477de72,0x5f7dfae0be701f7d,0xe70bf370d11116b4,0x3d11110111110110,0xca20548444409a0e,0x2306e78456c3a84d,0x703902db8e00001,0x8180740a0000e860,0x1d028200c0c00124,0x41ca4308081de03,0xa4540b90b74d0bc5,0xdab82d0b74d0b74d,0xc2ee1b42dc366668,0x6812c0610b337340,0x9603005a188c3409,0x6c864b0dca5b3934,0x6d1d00608c09853f,0x54b92f6b82dba6e0,0x352d0b52e1752dc3]) = true := by decide +kernel
theorem c688 : R 688 8 (p [0x4444,0xa44444400691a525,0x225222eac9082252,0x25221025222d4442,0xa40e2d9e399f1b9f,0x8ddfc68de75703b8,0xdc8270bbcccccc12,0x7409568f81838e71,0xa3799894ec9709e0,0x1e38e7312ae8d546,0x540c1c729724b84f,0xc1cf285896bd0b,0x78d2b76e4b84dc26,0xcccdcd095a10b016,0x6e6860300580c344,0x4016802c961bbb39,0x4f1dee843108608a,0x96e9a9759fd705b1,0x72fa970da96e9a96,0xe1b3334345301868,0x622cdcd14c161a1a,0x2229aa1a1b9695ba,0xd5dddd044cb98230,0x244c299aa5bbf35b,0x9ec7aa968ba9723a,0x96e590122202450c,0xc444cdf625cfb160,0x1622444cc844b160,0x1e2c5c4c9cb26288,0x621247e9173591fa,0xdd3701b85dc3647e,0x916e1b3333344411,0x6030c4604b01622c,0xcd0448c196812c65,0x9a1a08b0186812c1,0x46b4316430c1604b,0x5e5bdc7794c1923,0x758ab152ae4f8326,0x4000048000131009,0x66d81d0a205cd9,0x1500000c26420480,0x2838082a0cc46415,0x733956e7956efe9e,0xa55a26e0771b957c,0x98102040952a4489,0x103548c103040b44,0xc0a12a448d523740,0x918205c95669915c,0xb91024608172c58c,0x943e64f143e54dd5,0x2a5b6ea5b7646edd]) = true := by decide +kernel
theorem c696 : R 696 8 (p [0x11,0x111111001a5e8948,0x9548941888954895,0x4e511a7618088088,0x1501280b778eabc6,0xe7e4dceb8eab755b,0xd4c866dc704a4404,0x4444800000000280,0x2000020000c2029a,0x5349b9e4ddf2ea53,0x79c564dc303a000d,0x2f000028003a0187,0x48175e484001a7f8,0x18778934dc83808,0x9397c40d232efbf,0x7eb9afefd6e9b80f,0xefd70bb86c85edc3,0x444444a44440069f,0xa252202225225062,0x225222d0040a8094,0x119373ae373f2757,0x934ec2bc846dc744,0x4469db4dd1129111,0x29021111101116a2,0x544695a223d42db,0x84d06998373c22b6,0x1d4268381c83edc7,0x4006978002522220,0x2524000001500006,0x34ac08809cce4d27,0x26e793a5cba93f4d,0xc0ee2b2729800001,0xd000000c262021a4,0x5f4a0be4e0b2701,0x97d2fb65c364dc30,0xc0c002806918,0x1d0c002823a0181,0x80040517b003a077,0x94f15e023a05ca50,0xfd42e4bfae0b42d1,0xf42e0362e1b4316f]) = true := by decide +kernel
theorem c704 : R 704 8 (p [0x9122449d1,0x27449592d632b044,0xdd1225a8624ee1e2,0x24a8967b958226eb,0x93ce897279dc224a,0x892b044b6ce8a7cc,0x4ed34995727d1f25,0x76970cee1c3b5abe,0x75bb60018000c419,0x80d2f0202441800c,0xe7205df901001202,0x4809356c8086279c,0x80980fd02e4b02e,0x6b03f5ba6e0370bb,0x86c0b70c09089ab6,0x405848841489a564,0xc848900291010202,0xad570222a4481511,0x902911113278c99,0xccece2366a9b353d,0x9b9fa7ab3f3d9ca6,0x44444048081aa44c,0xcc405b08c12c2020,0x49a4e4c459829016,0xc2304a8899c6c4bb,0xb60a46e936150172,0x4548ab1166a7b052,0x3748096016dfa77c,0x989b0a9a2049352d,0x828502040812a048,0x912206a9182dbb71,0x78182040a1024489,0x1ba048c102e4ab3a,0xc8af4e09646eb6dc,0x918205cd54ed9b5,0xe4a123050f952a54,0xb6dd4b6ec8ddba00,0x740000000000,0x4800900c21a40444,0x5f4a0be4e0b2fa4,0xe032fb65c364dc30,0x3a0000004d0,0xf200000c02000120,0x240309a8e404440,0x5f4a0be4e6b2fa4e,0x32fae1770d9370d,0x11111a8e89488888,0x8888888948814211,0x1102a2222d4042df,0x84d08ad8350c1b9e,0x1d4268381c876dc7]) = true := by decide +kernel
theorem c712 : R 712 8 (p [0x1112902a2,0x222054026ada5057,0x2815102a34ed1029,0x9709a02054a40b57,0x51d5e9402480a205,0x40a81404a2281d01,0x18b9e25d5625f76,0x25aee25b9eeabea2,0x5d5644f6e3811111,0x356c0b0889a6e4c8,0x480817d6f4b02222,0x2666bd9315625019,0x37d6725b35cd9cd6,0xdf5ba6e03670bb37,0xd111d5e88815e96,0x8888948888815112,0x9101110ca2522054,0x406aba02203d2c34,0x83aec1b9e1a43a86,0x90715912db8e8888,0xd7b440a88948888b,0x5116a220544a4440,0xa8815011112910ca,0x3222202227fd0b9,0x61a41d761a41ade0,0xdcf0d20fcf223b71,0xc00000480912d770,0x266b996005012,0x241a660147708100,0x92c00a25f8600242,0x80491502c2b04280,0xe835bc28ee101245,0x59aa60144dd04fd8,0x101090a282e38554,0x35ac0c9112520244,0xc4c458578901226a,0x39315124c484b092,0x8d75790964240589,0xb152621a9f7261a,0xcc862fdfae4b8ad6,0x38ae6b6e9b80e2b8,0x5e2b70d111111290,0x2bdba881ceaf4444,0x4a40a880888142a5,0x253df28150111028,0x25445a814306a901,0xb474e96efd16ebd1,0xeb474d1715910db8,0xe00000000c484b02,0x84b9000000201258,0x1425c80001116050,0x9f2084088b0284b9,0x2812248481912e4a,0xb99cab77cab75e2f,0x52ae378adc72ad67]) = true := by decide +kernel
theorem c720 : R 720 8 (p [0x128602503a00,0x4418180d8303a004,0x44009404b1104a48,0x4301282564209490,0x8251a0404cd7efd7,0x25b56cbb5fad5c07,0x15c2ed5b86940a53,0xa94ea102d933aa4e,0x9102840a54a452a1,0x4aa52a14a848b6ed,0xd4eea7759b63dc16,0xea77efb6edc2edbb,0x781a222d444440af,0x4b44444a444440a8,0x8948088865129102,0xa204202203d2c348,0x3aec1b9e1a43a869,0x715917db8e00019,0x904008803300e810,0x1220c00cc8200248,0x9b16404000888314,0x260404c07e817258,0x173581705b74dc06,0xe1770d816e180001,0xd00000002000006c,0x38100000900124c4,0x44404dd327879,0x39ac9ba64e0326e9,0xc386c9b864444449,0x888a080888809b06,0xc450c4c0409afec4,0x40440df59c96ce6,0xb6face03870bb385,0xd9b8600000024030,0x1a7e40000258,0x800008004935ec8,0x141e04dd32787937,0x4c9cd64dd326e9b8,0x5dc364dc30001218,0x4c1827886000,0x9c026200c013044,0x49150c012040948,0x2141604024a0ab74,0xcabc3cab74dab9ac,0xab74dc2ee1b2adc3]) = true := by decide +kernel
theorem c728 : R 728 8 (p [0x161012222626024,0x58404b0b21496301,0x2024504c049880b1,0x31314286c9a1988f,0xd22e4b22e4b92e0b,0x6e9b80c8b85c8b70,0xd999a1a180c216c6,0x6e68603005b21a1a,0x1a00b2586e52dca7,0x8ec744118430254b,0x85d4bacfeb82d8b8,0xd4b85d4b85d4b70,0xc000486000090260,0xc0c0120024098803,0x4c092304049150,0xc012040410a17020,0x125057e95725956d,0x3b5705956e9b85dc,0x3655b86444948091,0x1626424584049b1,0x643498988b0928d7,0x57909642405898a9,0x31151a4c359a2fdf,0xae4b8ada38ae0b8b,0xdb80e2b85e2b70c0,0x486025000220c0,0xc06c3800111001d0,0x12c44129150c0120,0x40949080d4a04094,0x99afdfae4b6ad9f6,0xbf5ab80e2b86dab7,0xc88888e9016852c,0x84888b080f431311,0x6125626262e42a6a,0x91d62a45794a526e,0x42cd15c2ff5c9715,0xc1715c2ec5c0715c,0x2f15b86cccdc95a1,0xb0123085809174d,0xb37341160300580c,0x34440164b0059291,0xab0dca78ef29e3bd,0xd08608c21822a5c2,0xea5d67f5c16c646e,0xa5c2ea5c2ea5b879,0x998760e2102e9bcc,0x3b844081c12240a5,0x6cd81c5274a9d424,0x6afdaae4bfae0b6f,0xbb97dc2ee1baadc3]) = true := by decide +kernel
theorem c736 : R 736 6 (p [0x1999b9a,0x29809174dc311862,0x2cdcd14c161a1a22,0x29aa1a1b9695bad5,0xdddd044cb9823024,0x4c299aa5bbf35b9e,0xc7aa96d7a9723a96,0xe5c4747540152e9b,0xe82bd1d0a5e971d5,0x17a3a3a06d450d8,0x43c346c7295b77ab,0x94adc3c57b90f119,0x3ddcc66cd6efc5ed,0xb9ec5b56c7ab1723,0xb16e5850a142ad0a,0x6429d02e9b0a1568,0x532144853264c851,0x2f56ad3ab44916db,0xba0db6eddf741b75,0xdbc7d5b6ee2b231b,0xbec88888a1980961,0x111330160258c444,0xc4c04b18b899491d,0x62886024248fd22e,0xb322e0b62e5f52e1,0x723f48b70d999b92,0xb421623085809174,0xdb3734301802c061,0xa2200b40164a46ac,0x3776729e3bdd0862,0x10c1152dd352eb3f,0xae0b62e5f52e1752,0xdd352dc30c0c0000,0xc0220c0c0c0c622,0x1840430003008880,0x80820080980b74,0xc0b74c0bc5c0b82c,0xab74dc2ee1b02dc3]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (A (cs c0) (cs c8)) (A (cs c16) (A (cs c24) (cs c32)))) (A (A (cs c40) (A (cs c48) (cs c56))) (A (cs c64) (A (cs c72) (cs c80))))) (A (A (A (cs c88) (A (cs c96) (cs c104))) (A (cs c112) (A (cs c120) (cs c128)))) (A (A (cs c136) (A (cs c144) (cs c152))) (A (cs c160) (A (cs c168) (cs c176)))))) (A (A (A (A (cs c184) (cs c192)) (A (cs c200) (A (cs c208) (cs c216)))) (A (A (cs c224) (A (cs c232) (cs c240))) (A (cs c248) (A (cs c256) (cs c264))))) (A (A (A (cs c272) (A (cs c280) (cs c288))) (A (cs c296) (A (cs c304) (cs c312)))) (A (A (cs c320) (A (cs c328) (cs c336))) (A (cs c344) (A (cs c352) (cs c360))))))) (A (A (A (A (A (cs c368) (cs c376)) (A (cs c384) (A (cs c392) (cs c400)))) (A (A (cs c408) (A (cs c416) (cs c424))) (A (cs c432) (A (cs c440) (cs c448))))) (A (A (A (cs c456) (A (cs c464) (cs c472))) (A (cs c480) (A (cs c488) (cs c496)))) (A (A (cs c504) (A (cs c512) (cs c520))) (A (cs c528) (A (cs c536) (cs c544)))))) (A (A (A (A (cs c552) (A (cs c560) (cs c568))) (A (cs c576) (A (cs c584) (cs c592)))) (A (A (cs c600) (A (cs c608) (cs c616))) (A (cs c624) (A (cs c632) (cs c640))))) (A (A (A (cs c648) (A (cs c656) (cs c664))) (A (cs c672) (A (cs c680) (cs c688)))) (A (A (cs c696) (A (cs c704) (cs c712))) (A (cs c720) (A (cs c728) (cs c736))))))))
end Cp11u2d3
namespace Cp11u2d2
def R := chunk book p11u2d2 p11u2d3 742 11
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d2 i n := chunkSafe Cp11u2d3.safe ok
theorem c0 : R 0 8 (p [0x49,0x93164c593b58ed60,0x7c95efb1cd757b58,0x36f6b093c95efed5,0xd1c9aa12393164af,0x9c23fb586f25877b,0x57c725b27b423726,0xab01e4845d846c07,0x611aece4af6f6b1c,0xd80ebdbdaba3603b,0xfd7cf158e7b586e,0xbd7643c560dc560d,0xb1cd9b6c23607af9,0xd766be760db01c0f,0x6be7051b01d7af15,0x836c1b64fa142d50,0xb55f1bccdd4e86ab,0x543162c55fba15e5,0xb06d7571574eedb6,0xeba15e5844d0b55f,0x1a1aad50af9e2c55,0xd7a1f31421e87cb0,0x9d87e84216c2742c,0x7613b01d75e858c,0xf15836c27633b08d,0x7aed583715836c73,0x6a9af9c20ed62b06,0xdaae6d836c9f8ac1,0xb639b36d80ec6f61,0x1aecd846c0f61381,0xdfcf95cdae6d736c,0xa78a1c12fcaf4d73,0x7e57eebcf5d3af2c,0x2060fff2b9b653f9,0x5e9ae6fcb1bc1f60,0xf7f2c67661f9079b,0x19fcb34d8ce0ef63,0x3b1bd9f6b9b64fb0,0x6d93ecdb63783ad7,0x36c1b64fae6d93ec,0xf05bb01d4b01e2b,0x1e2b08d4b08d8df,0x15746bd7663b08d7,0x4716aaf5d896c236,0xdb84c1cf157460e,0x38abe78ac54b08d7,0x9ea5786c2362da9a,0xabd7625b15efc55c,0xfb01d80ec23603b0,0x8d75ec0762db08d7,0x46c0706faf5c1b6c,0x235ebb01c1aebe70,0x69b01d846c6f603b,0x1bd846bd7603b06d,0x7aec4b611b06d80e,0xc0f62bd75ebb3ed8,0xaf7d7aec4b603af5,0xd80ebd75eb833d4a,0x9daa58a962bdf52b,0xa362a58af5d4ae8d,0x7aebab62bd770983,0x2d4ae8c18ea57cea,0x58af7d4ae8d8a962,0xbb352d7b63354b64,0xd8c6c23631b2ad4d,0x562c23631aecd4b1,0x6d8af5d8460c35f3,0x82fd8e60bbdabe35,0xf3b08d8c6e075f3a,0xecd7cf358460b762,0xbd75ebb21d8af5d7,0xaecfb62bd762bd75,0xeb800d4a9daa58a9,0x62a58b03d4ae8d7a,0xebab62c1b70982cd,0x4ae8d8ae8d4ae8c1,0x5ea57cea58a962bc,0xb52b9f62bdf52b9f,0x62ba3520ab631b08,0xd8b08d8c6baf52c5,0xb62bd7611829d8ae,0x8d846c3f5f3b08d8,0xc6c0f5f3b03d7cec,0x1b611b03d7ce0a36,0x11b06d8af2d7aec8,0x762bd762bd75eb81,0xcd8af5d7aebb3613,0xa9613b5613b5613a,0xf7dc26e576b5580e,0xa580ebd76aba35eb,0xaead80ebd7709827,0xdaae8c136d57ced5,0x8825dad562a580eb,0xaf52c3b620936a08,0xf613b09d84ecab61,0x3822d80ec27603ae,0xbd84ec5b603af5d8,0x4e087613820d84ec,0x1b5f381fd84ec076,0x1db09d75ec0703db,0x9c0eec075ebaf5d,0x9f6c075ebb15ebaf,0x5d766c57aebd7039,0xb16c0dec735d1af5,0xc0d6bd765f819e09,0xeba360baf5d746bd,0x75d1818c0be05b02,0xb814c09f34096bd3,0x23810c07e03b01b,0x80cd7aed4301780a,0xd7ae027011b16c03,0xfa4036c9f00b804c,0x1e00b003af5d896,0xc875ebb12d7ae003]) = true := by decide +kernel
theorem c8 : R 8 8 (p [0x61389bd84,0xf55ad5613b55d1b0,0x9dab01e2b01d9a6d,0x575626b5d5b01d7b,0x6267131b59a25f12,0xd895c4a6d6a893c4,0x96d448ed44871580,0xebaf11fb0ec47735,0xab64d84e23761385,0x7d80ebaf119aebd8,0x4ec67aabd3603cd5,0xd1b12d84ec670458,0xad84ec27117b08d,0x8e6bd7603aebd84e,0xc67639b42d80f357,0xaec77613b19c31ec,0x27603b34d84ec676,0x3af6d84ec67603b,0x74d846bb3611b2bd,0x84e02722448915cf,0xc922a76a95e1915f,0x1b16d756a574646a,0xb16d896a6abcbc45,0x6457c64444e44446,0x454ed52bc322e0b5,0x2c5b23554d522be3,0x92c0752c0722c3f5,0xcfb83d4d55efb21c,0x8b0fc2f6c0761185,0x3d80ebaf52c5b603,0x887d8b621b611cd6,0x383bd846baf631a,0xecd4ae8d8c621763,0x1cd603808c8b0fd8,0x7ecc302040d57b3b,0xc9c0d50206a95024,0x6291ba0574ec3f5d,0x59182fff741815d3,0x81109af8c41e06a8,0x1105811038123148,0xb0fc0b0ec8880c0a,0xe9d84e1ff613842d,0x846bd7613822c8b0,0xfd8b6baf2ac2722c,0x2722c3f02e6ab30c,0x8b0fd746cb70bbb0,0x9d80ecd3613b19d8,0xebdb613b19d80eb,0xaf611aecd8460a76,0x13821dcb972bd389,0xfc11dcaf4dcb9653,0xe15cddd5fbc15d38,0x7edccd653cd72bd3,0x721f7721f35cddd5,0xfbb0fc3dec679ac6,0x7079b74d9f6c6701,0x5b0fd987358cec67,0x6e9b19d87ecc372c,0xc30b9b19d7b6c670,0x6b830d8c61eb5f3b,0x15f3b15f3b15f3ae,0x8d8879c3c61df5f3,0xb1bd8aeac3b6bab5,0xf3b03c3ae1d363a4,0x39e1cb5f3871d7ce,0x1c30dfaf9c3761b7,0xd986bd75e1ab61d,0x869f4868e4b619f0,0xcd865d7ce1930c7a,0xf9d74618b0c3860c,0x2fe17b5d7b18da16,0xbe7d21770b9af9d8,0x3615b5f3b1bc28ed,0xb5f3b1bd7cec0f5,0xf3b1bc20e0eb5f3b,0x1bc1a6baf5f3aecd,0x7cec0f5f3805c0fe,0x135f3b1bd7aecfb,0x5f3aecc2debb35f3,0xb03c147357ce16b5,0xeb859d0a16ad5aaf,0x8d0d56a862c58abf,0x742bcb60daeae2ae,0x9ddb6dd742bcb0b1,0xa16abe34355aa15f,0x3c58abf743e62ae9,0xd0f9613b0fd0857d,0x84e8580ec27603ae,0xbd84ec67603afbd8,0x4ec678ac6f639b42,0xdaae6d7c6ca78ac0,0xf5d1b12daae6d836,0xc9f5f3b06c2b7158,0xded5736c1b64fc56,0x7b1cddeed5736c0,0x7637b08d766c2360,0x7b09c01f264c5931,0x64eddbb58df257be,0xc73693ed5d1c9aac,0x73625ed60dbdac2a,0xf257be15393164af,0x9f6ed621c961ded5,0xd1c9abb57c725b26,0xc0792c23603b08c2,0x9f259a6c2362db01,0xc297b58e6c075eda,0xf9c28f162b06d8e6,0xd53dabe35ebb12e2,0xb06d846c6f631b81,0xd846bd7631850d8c,0x6c1b603802e2b06d,0x836c9f4285aa16ab,0xe34355aa18ac62af,0xdd0af2d836bab8ab,0xa776db75d0af2c27,0xe85a84ed0d56a857,0xce1378abaf43e62c,0xd43e584ec3f43558,0x4e84266c07613b01,0xd75e858cf15836c2,0x7633af9d83612f09,0x5b55f1c560db1cd9,0xb6be76ac1b8ac1b6,0x39b54e2b06daae6d,0x836c9f603b1bd7ce,0xbb35f3b03d84e007]) = true := by decide +kernel
theorem c16 : R 16 8 (p [0x46a915d1,0x9123248a922a48a9,0x5e1915d58bed756a,0x573e2f7179919b15,0x87e46a8bbc5d646a,0xa95e1ae8d75e46ea,0xe8d8aea573ebd79a,0x46ed55e98b9c88b8,0xc8a95d1ae8d4af0c,0x8dd15fb0ed4ae7c5,0x66bef23776c55317,0x6aebc8afdd4cd8ab,0xf70e186fe2ed6858,0x4dd75e11f9b141f6,0xa5786a5766a573ea,0x40864489123248a9,0x52a578646aae8d75,0x6a574646aae8d896,0xa6aaf5c5be46a912,0x3148a95246aae8d8,0xaea6aaf3d89646ac,0x992a580ea578646a,0xa962d9161fa9aa45,0x87e1af8bb5887157,0x5ea5747145b7b57c,0x7141eec235e7b15d,0x9a962db116bb15ef,0xb01c07e46ad55e98,0x1aa06a8102040950,0x244891ba060d5663,0x9182ba360b818206,0xa8b4c59e06aa1165,0x81aaa458e4574646,0xaae8d82e04586050,0x81224457e46aae8d,0x8ae46a8173557a65,0x4a9111f917058182,0x46a810f786ad0c96,0x1da1f3266a1f2a57,0x86a5af6a573ea407,0x64489123248a952a,0x573e46aae8d756a6,0xaaf5c57646aa95d1,0x91aa4456e4629152,0xa4566a573ebcf643,0x91aa46aaf0d82f26,0x4a911da95cf91aaa,0x6a91101a95d19161,0xf869e2ed61bc55d7,0xed5f1c5087ed08dc,0x560db15e5b15d9b1,0x5efb1049a95d1b15,0xeb91ab557a606ad5,0x62581aa040810254,0x912246e81835575,0x6460ae8d82e06081,0x61f81aa8583606aa,0x95eb81aa46aae8d8,0xae040a10244891aa,0x5cd55e991aabc36,0xb952a45a915f181,0x8246a815d3868d0c,0x9685a1f325b2687c,0xc55e1a95d9a95cfb,0x5047952a54ab09ca,0xa15ef95ab276c95f,0xd9561bb2ad757278,0xc18de3e5586e54a8,0xabcaa165595ab276,0xc95fd95c327895c2,0xc27655b2ae4b09e4,0xafecab19e4f12ac6,0x70cfb09d80ecd361,0x3b19d80ebdb613b1,0x9e4ae8d84e2ab92b,0xfb62db83cab19d7c,0x6cdb93c5746c172a,0xc6761f8a9d80ee87,0x631aecd8c6cdf613,0x80dca952b54ad542,0xd509593164afecaa,0xeac546bab93c453e,0x29b2b34a8a5c5262,0x8f2b545162872a84,0xa8a0e2c95d795c32,0x6695c2c2313faf5d,0x896542bf244f6277,0x13995c3557a7266a,0xe8d896570842c1e6,0xc27655b2ad80ec27,0x117b01d75ec27633,0xb01e6b09d8ce19b0,0xcba192cd343e4266,0xbaf92bdb08bcd43e,0x580ebaf611aecd84,0x73584e0332244891,0x92454a952ba32355,0x4af0c8af8d8b6bab,0x52b9f797bc8c8af8,0xc8915f39152a54ae,0x8c8d552bc322bc35,0x2b9f22bc392c0761,0x1b1cd7aea578645b,0xa6a573e45ba6be70,0xc9b01d4ae8d80ec1,0xb611b1bd80ecd361,0x1b03d80ecd3611af,0x3d8af5d8af2d80eb,0xd752bc35d1b15e4b,0x2ad7bec8752b9f5d,0x1b05e4b2ad7bec87]) = true := by decide +kernel
theorem c24 : R 24 8 (p [0x2ad561fd56,0xdd55ebae8d746c4,0xb71bb7cc6af54667,0x546262fb5d1aeaea,0xb31d747f6ac06d95,0x62a362d89ad8b6ba,0xbaacb75d1b12d87e,0x1fb0edb06d8e6d27,0x60daead8e7f58361,0x35ebb31d7aebab5,0xebfd5eb818c6a6ba,0x3197ae8c61e2f75e,0xbaebd746c175eb8a,0xed746c175ebae8e0,0xc629f797899de5eb,0xaf5d1ba0d7aee377,0xffba0d7aefff71b8,0x75ddb6f6b685bb6d,0xbaef6b093bb6dbae,0xbd776db84d75ee13,0x5d9b84c166e1304f,0xaf5dc26ba3625b12,0xd75634f60b8cad82,0xe30b1798b7d82ec4,0xb60bbc7c536f2313,0x188add06c4b741b7,0xcc3a6dd70abb75d8,0x96dd7073832d8970,0x5b625fd6f9810204,0x815f181aa3631af,0x9502446b646e815d,0x58d5d7564608d4c6,0x9e06681ab5464e32,0x3024460e2e723740,0xb9161ba8c8c115bc,0xd02e4a8a2c50e444,0x9e24b237444ebaf0,0x2e48c102e44161f7,0x2acab1a58d1c8ae8,0xc68633f23758b6ba,0xf02c3baac3b23057,0x46c170233b61f8cd,0xc39e1630a9b9bc27,0xebaf091cd08983fc,0x1c6baf063aecc15f,0x3413605f03540d50,0x2040812a04891237,0x40c1aabab2305746,0xc1703050b06c0d52,0x2bd703548dd5d1ae,0xbc0b9aabd3230574,0x6c4b02e6aaf4c0d5,0xaa840912246e8172,0x460817254a916a46,0xe817246081721cb4,0x3257ee87cc95d3a1,0xf315786a5766a573,0xed40b6850b542d50,0xb55efa1ab158c55f,0xba15d58ccd757157,0x4e32f195a19a3271,0x91a143557bebe717,0x1c55fba1f31574e8,0x7c8abd08c7d95685,0x87ebe7123888d75e,0x85a17166881c3e6b,0xe76b157eed573715,0x74ed5736be70ddaf,0x9d8e7157eeba362b,0xb55cd8c6dd971574,0xe11b9ad5736be366,0xdaf9d8debe75d9af,0x9d81ebe702b81aa0,0x6a81020409502448,0x91ba060d55d59182,0xba360b81820587e0,0x6aa918b81aa457f6,0xba36858173557a64,0x78ae8e68173557a6,0x40a1aabdf52448a,0xfec0b923c40b92a5,0x48b523740ae6c8c1,0x2b9b0e3a192bfb4,0x3e64f143e62af0d4,0xaecd4ae7da814c89,0x122464a952a54ae8,0xc8d552bc322bab18,0x9aead4ae7c61e30b,0x233488c1c8af9d4a,0x95d1ae8d4af0c8af,0xd4ae7c8af0e48a0,0xd4890d4ae8c8b0fd,0x4af0c8dd52b9f237,0x57cebe75f386ed7c,0xec1b5f3b1bd7cec6,0xf5f3b03d7cec6f62,0xbcf62bb362bcb620,0x4752bc362db83e4b,0x5ed7bed7b52b9f5d,0x1b05e48c0d9562ff]) = true := by decide +kernel
theorem c32 : R 32 8 (p [0x6666692c463a,0x2990c3434566692c,0x446f45305868668a,0xd161a29aa1a1a0ce,0xd621b549730876af,0x2da48d7ad57eed43,0x58d181b1610b5611,0xafbe6af1d846bbf6,0x11afbd7cec2b6118,0xe6d846bef611aece,0x2223bbb224f4746d,0xe530476ae8e206f7,0x6449e8e8e53047a3,0x9ac6747476d88a35,0x2c55e5c211ad606b,0x1dbc850f29edac63,0xd3a578ec635dfaf9,0xd856c631cbb18d82,0x6c63703b18f4f70d,0xe1b27888de1b5ca4,0x6f0de62413e1a40f,0xe223786d72d1bc37,0x8ed98bc46cf45b35,0xd436cd9e1ac58902,0xc6d4972358b15e78,0xd92358b15e78da1a,0x3628d63b46a16abe,0x79b3578f3576ebe7,0x203af9faaf9c726b,0xe7617af9d766a54e,0xd52c54b15eba95d1,0xb152c54af5d8af5d,0x4ae8c806a57cea58,0x8ffd4ae8d8a962a5,0x8af5d4b64d8c6c23,0x6318fed4b16d8b08,0xd8c6a58af5d8463f,0x75f38fcd8e63efda,0xc735f3b08d8c6be7,0x62bd75f38fad7ae3,0xe762bdf5efb15eba,0xf5c006c57aebd762,0x5b16c7c6c735d1af,0x5c7bebd75d1af5d7,0x463db5ebb05d746d,0xc31eb8f4c79e3cb1,0xe38f0c77e3bb5ebb,0x5c76ed931d98ebd,0x7ae3ab1d3b16d7ae,0xc171d1b30c73e39b,0x1cb8e4d7aec871c7,0xb27c716e535ebb3e,0xd896bd75eb833c70,0xebd767db3ec08e0c,0xd542c1b035488df,0xc8ae8c8dd5d1b12c,0xb9aabd323057463,0x7b02e6aaf4c0d5aa,0x40d52a048912374,0xc1aabab2305746c,0x1703040814204891,0x23740b923040b92a,0x54889bc8dd02e48c,0x102e43d6864afed0,0xf993c50f952bc352,0xbb352b9f5206f035,0x40d502c3f035548d,0xdc0d522bcf5d1b12,0xc0b9aabd322bcb5d,0x18dcc0b9aabd3020,0x408143557bf2488d,0x9c8afec0c1aabab2,0x3c5746cdb0304081,0x420549122bfb02e4,0x8f102e4a9522d48d,0xd02b9b23040ae6d8,0xa192bfb43e64f143,0xe62af3d4aecd4af2,0xda81ac8d522ba392,0xc3f235588dbc8d55,0x2bcf5d1b12c8d55d,0x1b70d4af2d7ae36b,0x2356ab05c8919245,0x4911b3a95d1af5d4,0xaf0c8d55d1b70d4a,0xe7d7aec8723546b6,0x4589152454af0c8d,0xd52b9f23776c5531,0x76aebc8afdd4ae8e,0x2afdd8c5dabcf62b,0xcf62bcb8abcf52bc,0x352ba352b9f52ba3]) = true := by decide +kernel
theorem c40 : R 40 8 (p [0x88882,0xbd1d512794c11e8e,0x8db04878b31d5067,0xb6c11e8e8e888a55,0xcf46de82b648b6d4,0x87715db622d98eb3,0xca7b6f6de53c74eb,0x18e6cd605b18d77f,0xa5856c631fdb18e6,0xb18d85ec635d9b33,0x11622cc461a2990c,0x343456241c923fb1,0x1623db5968a60b0c,0x861ac91dda2c19da,0xc436a22e600ed61b,0xb11868b0676ae6da,0xa22a98693672b55f,0xbb55968b31468b08,0xe6cd5e3b08c8e6c2,0x39ba7ab08c756c23,0x645b08d7671110b7,0xa3b224f4746de530,0x476ae8e08df1663b,0x204f47476d823d1d,0x9007a222adb24478,0xa4278cb31d67b6d9,0x235ed233f152bca7,0xb6b18e6cd605b18d,0x77fa5856c631d3b1,0x8d85ec635d9b18e6,0xf70de1a878a8d7bc,0xa46a9e22c48c6378,0x6f3122ff0d63c546,0xbde52358f111bc37,0xacb5e6b648b7cb6c,0xedb3146d9b3c358a,0x15fd8d6235a8d8a3,0x588d623768dda358,0x8d4a957cfa74af1e,0x6aefd7ceda75f38f,0xcd7cfa57cec135f3,0xaecd6ad7af5eafed,0x6dd7b856dd5e7915,0xdead4aa48a644f7a,0xf579eb6ebdf2b6eb,0xd5a94897957ef957,0xef970e55cdbdca44,0x7caf579ef57ee957,0x96c579ef579ef588,0x6978b1205a55e5b1,0x607e9d2bc79abbf6,0x7b69d81fa581ec1,0x305faecca9542550,0xafecad5925488724,0xac92abdf21f9542b,0xfb2b558959256495,0x6a43b2b762b592d6,0x29562d62b193c78b,0x1ce6cd5e3cd5dbb1,0xcc7dfa7ab1cd85ec,0x735d9ddbabfb5fda,0xf0ee90dd7877573f,0x5486642f5fdaf3ee,0xaf0eeae7c856c435,0xfbaf0d7ee4275fba,0xf3d7eebcb211af2d,0x82ebdf643cd9abc7,0x9abb7d3d590ec2f0,0x5daecfb86f0de1af,0x7948de1aa788b120,0xf8de6241be1bc35e,0xf2d1bc4171ac7888,0xdeb3d46ce5e5a358,0xd91aa6cc562ba3b3,0xc35eb15e78d7a358,0xd11ad468d42946a9,0x1ac57cfa74af1e6a,0xefd7cfd57ce39f5f,0x3b04d7cfa57cebb3]) = true := by decide +kernel
theorem c48 : R 48 8 (p [0x6,0x22c45999a1a2980c,0x3431168ac4616a92,0x5bb511730a588c29,0x622cdc454c530586,0x86888a6a8686e5a5,0x6eb5777740912a74,0xa9d2a74cd5dbe9d2,0xa4796a585ea57671,0xa623a3aa08f2982,0x3d1d0a6096703620,0x89573d057a14f475,0x4576d823d1d035ea,0x15fdc50d631246c7,0xde53ca794f29e3a,0x758cd62bc79abb7d,0x3d588ffd8cd62c2f,0x62bb38888e8e0b04,0x7a394c11e85304af,0x81b1c160cc113bd1,0xd1c1602f472988bd,0x35ec95e1c051b03,0x588d63c378a9de53,0xca58cd62bc79abb7,0x5f3f5623c762c2f6,0x3358aecd88b11666,0x686832c061a188b4,0x5623cc588c1952bc,0x360a46ec0152b9f6,0x22cdcd064add60b0,0x44ec31186832c161,0x90c372d2b7582f10,0x5da3a048953354b0,0x2d4b02f6aedf4f55,0x23c352d8b52bb388,0x88e8ec823d1d0a79,0x4c1152ba3881b1d9,0x47a208a9e8ec8ce,0x8e8edb1146a592b9,0xf8c1b1c37948d255,0xf152bca794b19ac5,0x78ec635dbe9eac47,0x7ec585ec5766c66b,0x11622cccd0d14c06,0x1a188b11253928d8,0x8f316230254ae7d8,0x291bb0454af0d88b,0x127db9a04a95e1b0,0x586230454c34196c,0x8686e22595215b57,0x3471d812254cd52c,0xb52c7f9abb7d3d5,0x48eed4b0bd4b5ee2,0x222cc729823d5127,0xa3a36c4598edb047,0xaa0cf474598bb7aa,0x2ba3a2ce56abf78a,0xb31d67ab6e18a92e,0x794c45edb1278e9d,0x631cd9abc7631aed,0xf4f5631cd6318ecd,0x8c6c13631aecd998,0x8b1166888a6430d0,0xd1589372492ec458,0x926dd114c161a1a2,0x2ed247b511731154,0xae8da2c6d623662e,0xd8a6a868b0dd95aa,0xfddaba8b47458a34,0x5847366af1d84648,0xb611b88f4b80d846,0x3af611b0bd846bb3]) = true := by decide +kernel
theorem c56 : R 56 8 (p [0x173775737e5737,0xe57ef7574f54a064,0xfff2bcff2bc3bab9,0xfbab9b5cdaf0d736,0x4fb5cdaf3d736ba7,0x5cdae7d746c8763b,0xb1ddd1e4f75dfb1d,0xd9aec8760f836d75,0xe74ea53a94ea53ab,0xcb42849e684eaf2c,0x9de7529d4a7509d4,0x2770af2d97f44e93,0xad2d15e5c5a2878d,0x15e5a15efa54297c,0xaf2d0b15ef939d0a,0x55e7af2d97ec1bd3,0xa578f3577ec1beac,0x1b60f834d75ec1b5,0xf7b138d88f316231,0x4a70b05237614b11,0x852c45889166230d,0x14c061a188b37345,0x29c2c161a1a1a29a,0xa1a1b9695bad5cd1,0xd0244a99aa66a960,0x5cd5dbe9eaa47c6a,0x585ea5766c4588b4,0x56230b54af3da88b,0x9852c4614b116666,0xe22a6298091641c3,0x118622cdcd14c161,0xa1a2229aa1a1b969,0x5bad5dddd0244a99,0xaa66a95e3cd5dbb1,0x6d3a91efa9617a95,0xd99123148ed22a57,0x3e46aa95d19126b9,0x162454ae7c8d5524,0x5491db176b0dc8c1,0x5317691624535ef9,0xce4f163176b152c,0x3761baf5fefd619f,0xd5f9aeed7d6bd71e,0xdaf5d806bd75d5b3,0x333496224df26dc3,0x45331ee1a189aec4,0x48930c97ed144b3c,0x2c16095ed0c49f86,0x249c5121f0b54311,0xee08ded1b49a64cf,0x8adb8598f6457c70,0xa589971498f1b588,0x917c89e43f217b51,0x6da08270244cd9b,0x358173576f366e9e,0xa4031ebafbd85e0c,0x75d9b11622cccd0d,0x14c061a188f31623,0x14a70b511730a588,0xc29622c448f34530,0x58686868a6a8686e,0x7a557f6d5cd1d024,0x4a99aa66a95e3ed9,0xba5856a47a6a585e,0xa5767dc3786f0d53,0xc446d7291bc37989,0x30c97fdc4548dae5,0xa3786f59eb3b7a2d,0x9aea1b66cf0d7ac5,0x79e36868d1a346d3,0x1f235ec95fd8d623,0x648d52352b125d8d,0x4a957cf366af1e6a,0xedd7cfd57cf357ce,0x3cf5f3b04d7cebb3]) = true := by decide +kernel
theorem c64 : R 64 8 (p [0x16ad7ab5ead7be,0x56af0dedd5b7579e,0x56f4aa4ad65675af,0x56bd5e7ad2b1bd5e,0x7adba956e55a55f7,0xab9bcab9b7b772ae,0x6d79ec572ade57ab,0xcf7be579ecbf7abc,0xf7be579ebd34abcb,0x7a95796c579e9573,0xec4816c0f5f7b60d,0xb073577ec0f683b0,0x3de0ec0f5f784bd7,0x5f870f9c3e70afed,0x786557e2b9f2a995,0x3f0f9c2bcf2a5f1c,0x2b9bc25475fbae6c,0xa8653f5cdaf3fcb2,0xfd796c17f2bcb29d,0xb36e6cd5e3cd5dbb,0x36faafbd83e12b5d,0x7f1e2ba75d3ae9f8,0xb0dd796be35ef94d,0xd7c6c17e2bd3299f,0x15d3f160794bca57,0xc57c6cdbe2bd35ed,0xf1293b2bd7b65235,0xedaf8d82ebdb661b,0x3d74ecdb639b54d,0x896ba75d3b27d9b6,0xc1b203af8d9b6c0f,0x67db36dca6c736a9,0xb54da916a85aa18a,0x44a3e858a1524629,0x18abe32305746c17,0x6ad62b58ad62d56a,0x5135d1940d893cda,0xc56b15746d5796ba,0x360ba961bb0dd7ae,0xbff64db26feafcd7,0xfebeb5ebb7fd7aec,0xc75ebaffc0000048,0x912b9f00002228f,0x9605097202448250,0x3a04024b0284b90,0x3a00248a8160509,0x28781d03a0740491,0x5222585608051251,0xb027781016050973,0x244956279560595,0x5db959ba7a9560f8,0x38d75e557de00074,0xe80000011352c0a,0x3b84049d61b80903,0xa000004058147708,0x1d3ab9f03ad140e9,0x1d2ab9f0a3b840e8,0x9003a40581475736,0x74e93ac080e9605,0x1dc31468a15f7a16,0xc1a128bb09dfce85,0x7de8583ec075d7a1,0x5f791111d2222868,0xac5484955cfb012c,0x2b048a9111131315,0x212c04b0ac122226,0xa275809092aba728,0xa50cc5492955cfb1,0x52c2b078a9562a47,0x4ab0dd809582c54a,0x942e4b13e4b02e4a,0xefd846d0792c1f61,0x1aebe4cd92befaaa,0x734e697375e6a828,0x5c4a513a734e68a1,0xf5e6a8285c0b4b9b,0xac2657874b9b1250,0xba734b9ba5cd995f,0xbd2e6c4ae9e97379,0x6b284c55edb13e6a,0xf1d7b65075edcd5e,0xdf5657b07c1bebaf]) = true := by decide +kernel
theorem c72 : R 72 8 (p [0x193264cad5ab70,0x99bab4c9d925a732,0x65ead5b84cdd5a65,0x2968d6995b84cae6,0xd699da65eaf3d7ee,0xc5733e5eaf3d7366,0x52b15e7a55e5ed5d,0x1a55e5ed66fafbe6,0xaf1d9bebbf607b0a,0xd9bebef66fafbc28,0x6bb33a7689d4bc4e,0xc14abcb3ad54966c,0xea52c99d8294eb12,0xc5a13b4574e760d1,0x3a57f6b45a9d62bc,0xb2b5954d2f162957,0x9685796bdf6ac583,0x7f7eb0cfeafcd836,0x53760daeed7fec03,0x60daead1111292a8,0xb3e949488880059b,0x4aa4aa2c7a525220,0x5404a4aa72948955,0x851283112a9ca553,0x94a4aac28150b2e1,0x807528ace54f4a44,0xa2ac0209e4dc605e,0x2edf26e14cf3aafb,0xd83e13f5d7d579aa,0xa734e6a82adc3a59,0x3a2c7d55390ab72b,0xcd39a735416b2abc,0xd790abcf7abfbc83,0x5e5ed6525207ae9e,0x6ae9d78f3576eba7,0x9aba7eabef60f84e,0xd75e948b5111102a,0x54444082c5a5252,0x2d7a58740b4e51ea,0x572145a888b502a2,0x22d0a08b502a0544,0x3288088b56958d02,0xa2d45bcb4e87259a,0x95816958173576e9,0x4a5e97aa56c584dd,0x75e0000181800004,0x484b02b173600181,0x8000054843030030,0x80b028312f10c0,0xc60a04b02986960,0x160c0cd02bc702bb,0x70252b03d57dec1f,0x8abaf0336aaaaaaa,0x8299c1257fac3558,0x6aa8299caac3e57a,0x74b70d612b84af75,0x5e5cd05a5cde52dc,0x255f2a3d1d8bc66f,0x1605f12bbaf6dc47,0xc4a4ee3f74b84cd7,0x5e00001430300000,0x89a96056790c00c0,0xc0000222c0a0c0c0,0xc002a0a1855b29f,0x860063058a58159e,0x5ac96015cc0cd02c,0xb02bbf0252303d5,0x7dec1f603aebc0cd]) = true := by decide +kernel
theorem c80 : R 80 8 (p [0x555555,0x55055abcfc4a5efa,0xaaaaa7ab52adaa5c,0xdd505a5cde5255e5,0xd255e5d14ac4bd6b,0xdb77bbbddfc6bdb8,0x3daf6da0ebdb5f7b,0x3d85615b7bb952a,0xd4aa12b164979caa,0x12ac64c92b26a958,0x2d4ac56b14ac55f1,0xb52e9b12dda142bc,0xb5efc5db15747b4b,0x4ec735ddaeed9fff,0x57e6c735f5affd80,0x6c73693b1cd77600,0x18199c4000088b,0xce58158e43303000,0x4811176cb02b1c80,0x60063175c0b02b0b,0x9e18180242290122,0xa580608566102db8,0x156141601903a40b,0x28c0aedc0e902c2b,0x5f7b04c2a6e6f03a,0x40e81d0000000026,0x92424029dba0d430,0xea55e581d242d24,0x8481e2014edd0000,0x3a949a490900a76,0xe80004010900a074,0xe96cc3969d282120,0x650e942c0b43a76a,0xefd0b0ad0afbf6b4,0x2d0e923a45488888,0x99988ab616158245,0x4bc65df2c2c22b09,0x5a49176c8899a4b1,0x592c04a889898984,0x9172f8b5e45455a1,0x84c168e4e992c0b9,0x2c7f9abbf92c2b5f,0x7b04e4b0ee4e9666,0x612cd11065a2c216,0x2b157bf00580c55f,0x1b175d99a221a00b,0x15802c259a19b04c,0x166b14b87662b30,0x58b00590c55d3c74,0x21edb057b6c01030,0x622c92e3b08d89f3,0x578ec235dfb08d85,0x6c63609b08c29ec2,0x39ac23d3554e69cd,0x555050b894ba74e6,0x9cd173eaa8285c2e,0x5d79ac2657874b9b,0x6a5c7a735868cd2e,0x6da970eb2ae6eb29,0x737462af6d89f357,0x8ebdb2dfaf6da8eb,0xdb615b2bd83e14b6,0x859d3a952a53a94e,0xaf2d0a12dda13abc,0xb2dba54a74b6694e,0xa12d7a13a9579745,0x2d15e5c5a2d68ae6,0xd0af7daa14ab9b5e,0x5a162ba32d5a14ab,0xcf5e5b15d837a74a,0xf1e6aefd836c1360,0xdb0ac28ed0b60df5]) = true := by decide +kernel
theorem c88 : R 88 8 (p [0x11116a2d44,0x444440a8f729a3c2,0x36a2d45a888888f5,0x2a01084caf579e8,0xb532bd5e7a2d40af,0x57ee9595ca252654,0xca8152b2ae6ece5c,0xa954145028f0676d,0x62fe9d2bc762f9a2,0xd8bebb762ff562fb,0x4d8bfa58c6d0bee,0x1bc3786bde52c4d0,0xe3786b1e52c4d063,0x79899ff86f0d7bcb,0x46f19ec6b1e33b8d,0xe2b678ce764cdfd9,0x46b1b2358d9335b1,0x333d9e1af58af3c6,0xbd1ac588d92c5746,0x346b17abcf1ac46c,0x962bdf1a364b15ef,0xaf9f4e95e3cd5dfa,0xf9faaf9ccc6be760,0x9af9f4af9d767b4c,0xbec54b152c70a964,0x1996ccaec54b1526,0x53327992d8991cc8,0x7e4c7f75898ecc6e,0x63331798acc4e623,0x30fe1dae58986cc2,0xfb58af3c846c5763,0xe58b12f5b15ef96a,0xd8b129daf3d97ec5,0x746c57be4e763366,0xcd5e3cd5dbe9ea61,0x3307afbd85e16f5d,0x99d3b452a55e59d8,0x294eb5426073a978,0x9d8294eb14284ed1,0x5d39d2ffd13ad68b,0x5a2857be978b15e5,0x97bd0a55e5b58ac1,0xb5fffd619fd5f9b0,0x6d7fec1b5f5affd7,0xfec1b5d5a2222525,0x5182d2929111000c,0xe954954e5292910,0x2a025252556144a4,0x4a0c44aa72955852,0x92902a050c030181,0x7cd292a81281b26e,0x302f176f93717df8,0xc2b12bef0b1aebea,0xa9cd39aaaa0a1704,0x97fe9ce15e9d39ac,0x3554142e5152fdd3,0x9aa0b594b5737595,0x84ec5e3378af1f89,0x7dd7b6d47e2c2b65,0x7b07c2bebaf00007,0xa1818000044d4b02,0xb3c8600606000010,0x1605060600001565,0x68a1858060856790,0xcc60c2c0acf25058,0x640cd02c0b02bbf,0x2bef02c2b2abef6,0x3aebc0cd3a752a5,0x4a7529d42557be86,0x9d72bcb5e997cd2,0xa53a94ea12a8609d,0x73468a5a3168b583,0x4573695796bcb4a8,0x50f95e5a1e297caf,0x2d7a6876af2d0ae7,0xd2b10d836bef9abc,0x79abbf60db0ad836,0xf07639b42d836bef]) = true := by decide +kernel
theorem c96 : R 96 8 (p [0x155,0x55555414c9d5f129,0xd4ebcd51d3eaa9ca,0xd32d4cd2e6e9736d,0x4e9754b9ba5cdad5,0xcdd2e6dad1d275d1,0x3a673311af6e6b7a,0xdbd6bdb3a3af6dc4,0x6bdb6dfb8bdc0619,0x75d7d5555555055a,0xbcfc4a743aaaaaac,0x2156e2daa5cd85ca,0xb9b5cde650b5e573,0x695797415eafdd79,0xebd3ce3452b15edc,0xd9abc75edaedd7b7,0xd57b73581ec1f0c9,0xaebd1116a2d445a8,0x88881502e539f80d,0x39da1cdde9ccd16a,0x1cbd11111ea0540a,0x8995296ae6c0e56,0x8b51296ae6d32bd4,0x32959573609952a8,0x28a051b21964c36c,0x5fd3a578ec5f393b,0x17dd36c5feac5f5f,0x7b17f4863d75e888,0xb516a3d45a888881,0x502e539180d38fa1,0xc6de9c5d16a1c4d1,0x6a2223d40a814113,0x2a52d5cda657abcf,0x4ca070f4ca995296,0xae6d32bd5cda654c,0xaf57ee06ab4ca954,0x145028d90cb266b6,0x2fe9d2bc762f9c2d,0x8bf358bfd58bec13,0x62fe90c5aebeaa9c,0xd39a5cdd79aa0a17,0x129c1e9cf9653d39,0xa381d79aa0a1702d,0x2e6eb0995cdaf0d7,0xa74b9b126ffa734b,0x9ba5cd995cdafde9,0x73624d4f4b9bcb59,0x4262af6e6cd5e3af,0x6cdf6bdb9abdbeac,0xaf645861d75eb56b,0xd5af56bd5af57eeb,0x6eaf3cdee9549bcc,0xdde6eb5af56bd5a6,0xe77abcf5b752adca,0xb5736f579f94dc79,0x5eae6d73695796f5,0x2af2d8a55d3b1333,0xb03f4e95e39b7d77,0xec0feac0f609b03f,0x4860dc76b9bbab9b,0xf2b9bf2bf7baba7a,0xa6db36b9b4fcaf3f,0xcaf0eeae7eeae6d7,0x36bc362bae6cd9eb,0x9b5e7ae6d74eb9b5,0xcfae8d90fa74af1c,0xd96bbfd3d590ec8b,0xbfb8ec0001e8000,0x90126c736190d3,0x5f92505a6bb5e781,0xadc00000d6602404,0x9011abc1680350c0,0x12024d566a7b397,0x2866598a05441e9a,0x8cd3e516c92503c4,0x32915b261724a060,0x81a6cd2e6939b366,0xaf1e6aeff4f55f7b,0x4f4e90bdaebe6cd]) = true := by decide +kernel
theorem c104 : R 104 8 (p [0x193264cad32b4,0xcad327bf3a7bb3db,0xbd5cd995a6709d3d,0x9993d7995a656af0,0xcc9d327737a65cad,0x7a6e7359bd3a5b35,0xa74cf7a74b79dbcf,0xa74cd5dbe9eba748,0x6fd75e142850a142,0x995a66e8572bcf5e,0x989527ab0a7a70a1,0x42995abc312b4285,0x3214cdd0ae579eca,0x71215e8512152b11,0x3058af7cf4679f60,0x7cd9abc79abb7607,0xf5607b07d81f3437,0x6baf45a8b5111111,0x110ca055b7420f36,0x879745a8f516a3d4,0x32b4f2609516a223,0xd447a86516bd5fd8,0x22d44328b510ca05,0x5b741116ad03a807,0x7804f19dd2e94ba5,0x2e99abbf4bd52b04,0xd2e90dbaebc2b90b,0x742850a14c853214,0x481641857215cad5,0xe785726578616e89,0x8216e850ab579e14,0xcafec2890b74c993,0x2144815ab4ead124,0x573fa573fa573fa6,0x6aedf4f55cfb62c3,0x66baf00000000012,0x252ae7cb8f1e494,0x16a55e78000001d0,0x1202796a5006a180,0x24312ae7c808d5e,0x194312921024a0f4,0x908d24a0f529e2c8,0x8d31b92503041ea,0x53c3b5d2d578f357,0x6ed7ab5609b5d21a,0xf5d7b5d28b516a22,0x2222220540ab6e84,0x1e0d169dfcef68b5,0x16bd5e7a2d45af57,0x9e8b516bd5e7a055,0xb750eee888886569,0xdcd16a055b7796a5,0x44328b510ca055b7,0x421296f16bd00ef0,0x9e2a633317a5d29,0x5b06958ff3577e97,0xaa5609a5d21ab61d,0xa2222223d45a8881,0x50ce53b780d3b5a2,0x2226545a88f502a1,0x90445a6529102a56,0x55cd82255051447a,0x9595736815edd4ac,0xab9b0a299428d90c,0xb262b62fe9d2bc76,0x2faefd8bfd58bfa5,0x8bec1362fe90cfae,0xbd1116a2d444a432,0x888150cad3b3841d,0x8d16ad5e7a2d45a8,0x8b50ca21940a8641,0x116bd5e7a2de3afa,0x2d45a652916a054a,0x5ab9b044aa0a28b4,0xef067189d2e94ab,0xc74a75b62fb51d2e,0x94ac134ba4336baf]) = true := by decide +kernel
theorem c112 : R 112 8 (p [0x2d5af,0x56bd5af56a552687,0x403ad7ab5ead3dfb,0xd5e7adba956e55a7,0x577abcfcaf578794,0xe46bcf37b9b1f2bd,0x5e7af3d2af2dea55,0xe5b14ab9f6268360,0x7e9d2bc7635aefd8,0x1fd581ec13607e90,0xf1b38eedd5fddd5e,0x7dd5e1dd5e5b20cc,0xae8033ebaf3cf96b,0xc3bab9fba76f3b3a,0xf0ce7e6c3347af3d,0x79ebcb5e7ae7c83e,0xc6b635b1ad78ec6b,0x5dfe9eabef609877,0xd9c70b6168dcb0b7,0x92bd5e7c2de4af57,0x9f0a790bd5fbc015,0x2c838db0dcfe630a,0x798c29e630a780b1,0xab0054b20f94b13f,0xfc74741eef94c01e,0x81b097928de02352,0xa9aa3638ea5e43dc,0x87b90f2963a58e9d,0x2bc79abbf63d58b0,0x4d8e962bab40fb73,0xd036a58a05d4b140,0x9a962ba352c83343,0x995cff67d3627c76,0x27c33dbb13d59e6d,0x90678f3c19dacec6,0x7536274339db1aa7,0x1f3839bccdb66bfd,0xac57965ef625bb62,0xc49e6c58ae8d8994,0xd776bbb5ddb26fea,0xfcd776c475ffb00d,0x776bbb0edaead111,0x11ea2d407a02d111,0x102a05403a00c0ff,0xe7fb45ab51ea23d4,0x3d7a057a7a740a08,0x77744a5a74f4a439,0x7a054a3899c0c0d6,0xe89950feeb4fe68f,0x50fdf94fd6815edd,0x40a7e73f181abcfb,0xe7db4aa02dba013b,0xc8361867f327e9d3,0xa59473576fa74e9e,0xabef609e9d21cf5d,0x7a2d45a888888888,0x1502ad3eb841f4d1,0xea2d4a7abcf45a81,0x5eaf3d296b903e7a,0x2d45ab51110ca054,0xa08894948815296,0xf9044aa04a807783,0x38c96966a56c1a55,0xe3d15dfa5ea95826,0x974872d75e8b516a,0x222222220540ab4f,0x96107c74ca8b51ea,0x52dc209516a222d3,0x2886502a05044432,0x948815296f9044a5,0xa07500ef067191d2,0xe94ba52e9a2bbf4b,0xa52b04d2e90e3aeb,0xd16a2d44444445a8,0x650ca055b7420f86,0x99516a3d45a09516,0xa22222d0a8b50282,0x2d44a45a8f50ca05,0x5b741116d01d403b,0xc417013c63b4ba52,0xb60d2b60e8aefd2f,0x54abef4ba4386baf]) = true := by decide +kernel
theorem c120 : R 120 8 (p [0x72e5cb9,0xc2e6edd83050cee5,0x7a6e7cb9bb760b9c,0x386eae6e0ae6d0c6,0x85ff285bf2b9f233,0xb05e6b05d816cb75,0xdfa15d856e3f74b8,0x86d75e0000740030,0x480146d23a064ea,0x14c0e80006009001,0x2404740c80060090,0x121044e8213c3003,0x808e8212cea11c8a,0xf6d22bc4740c1433,0x50b02d0aeff4b0ad,0xa10d0b22d8c6baf,0x4334c993265786b4,0xcadc266ead32764a,0xfcca0ecca0dccad,0xc266ead32bfb3a65,0x6995b84cae6d6dd3,0x2762b10f2a0cccf9,0xca67695cce942f6a,0xe8ceb0df6b37e6cd,0x5e3b37d77fa7ab37,0xd05ecdf645885d75,0xe889494888894948,0x800752abca525225,0x522002525255614a,0xa728f52911292912,0x8a82a20220540a18,0x743b26e2f1f104f,0x8bb7ceb9358bec13,0x42d0baaaaaaf3541,0x42e255efd79aa5fd,0xd55050b8569736b9,0xb62bd55355cdb10e,0xaa973665736bc3ac,0xb595464af6d8eec7,0x7747af6d056bdb71,0x9af6d9aecaf645b1,0xcda17060c183c574,0xeb9f61bd5aac4baa,0xc1782bd3830504eb,0xa75cfb0dd74756ab,0x5e0af4d7b6bdb66,0xfaf6dc66c5b65bb2,0x1e0c1661b2dcd16b,0xdb61faf6eab05d7b,0x6c9f5ebaf5eab05d,0x9becfb5d1b12d96e,0x882345a8f516a3d4,0x5a815eaf3d02adba,0xc516a2d5a88b511,0x1102a055b7421b9e,0x8888886502a05044,0x4a4a440a94b6e822,0x5501d403bc19c65f,0x4ba52e94ad839abb,0x74bd52b04d2e90f5,0xaebc2b90b742b90a,0xe56af3c2b932bc30,0xb74ec102c830b742,0xdd0abfb0b756af0c,0x2dd32bc30b74eaf2,0xc0b20c2855a14c85,0x1214c9932144bd5a,0xb4ead124573f3573,0xf3573ebc79abb75e,0x5f55cfb04c3cebaf]) = true := by decide +kernel
theorem c128 : R 128 8 (p [0x180240000c,0x800013492120144d,0xd013904048226c30,0x8a80921206080513,0x7404800009124024,0x8480513740001829,0x9035984010905a26,0xe94109032257f656,0x69560595605955df,0xe9615956c5ed5d79,0x59a1818000014000,0x1880960509720272,0x809044b8601d012,0x244a24c000004b0,0x92a424ac10a00002,0xc0a00c4424284b92,0x82c0325669560595,0x605955dfe9615956,0xf91705959b99999,0x82448102be303071,0xcc15e9e666091204,0x4c1cc138070d5f80,0x700c1cf3057a6576,0x8182758870594f56,0x6d55e3d55dbe9eab,0xef60fb16d75f5668,0x60600600001135,0x2c0acc2199043030,0x80b02830ec1,0xc68a1819800d4ab,0x1a8306160566128,0x2c03206681605814,0x478171181701b08d,0x83ec075d7819a001,0x8024004800011352,0xc0a12b9b0c130404,0x80900000202c00a0,0xd4308a901006a024,0xe953500602c0a12b,0x9b28212064acd2ac,0xb2a88b2b3580ec2,0xb2adb7603aebcacd,0xc0c0c0c0c002,0x26a58159e4300303,0x30300080b028303,0x303000ab03110e8,0x830c68a1806a30c6,0x8a18580609592c04,0x25819a058160577e,0x50fe074afbd83ec,0x75d7819b55554e6,0x9cd61a72156e1d43,0xdd79aaf34e6bcd39,0xab72a9cd61ac358,0x42d653df2bcf65fd,0x79425c7af2f4d3f5,0xe50ae9ebca5235ae,0x9e6ae9d78ebdb5df,0xae9d0eeba7d2bef6,0xf887d75f9999073,0x48902057c6060e3,0x982bd3c839982448,0x112060e39cc12240,0xae6e0a1cd0df9170,0xaed0304ea11eacda,0xac0baabbf435b0ad,0xc7ee9762daebeacd]) = true := by decide +kernel
theorem c136 : R 136 8 (p [0x555579aa,0xaa0a1712a44e921f,0xe521754907c2903a,0xaa0a170cd2e6d736,0xc57a32b9b5e1d35a,0x5cdd2e6d7374d696,0xae6eb29736762af6,0xf4e95e3af6dd36bd,0xb45faf6df06caf64,0x588bdc77998bdbc5,0xd3e62e9f3048902d,0x51fe057b78b9bc47,0xdae9d1ef8ba7c479,0xe660912044815ede,0x36ad7b6dabc5ede2,0xf6caa3bf17b798bd,0xb3abdb65795c5ede,0x319d7b6d5362fe01,0xc02bdbc633956119,0xd6e9af6daa6057b6,0x766af6d1d6bdb5d3,0xb2fd7b6ba7657b0d,0xd87e8e7471b0fd82,0xeba75e9a37d1b6ba,0x746bae9d1a6c3746,0x7a32d87ecb7463af,0x4d186dab5edaf6d1,0x7ecdf6a1b27d7b68,0x8b5eda0ad7b6e0f6,0xa19c9d7b6c3f5edb,0xff4af6e6b2ac8e6,0xcdf6a1b50d87e8bb,0x45bb12c300486009,0x459864116924240,0xc100a26e80001900,0x12024e9349212014,0x4dd0120000040424,0x280003053201004,0x241689ba504240c9,0x59a56695605955df,0xe968395609ed5d79,0x59a040810375a818,0xb240a2ac0a29c091,0x92440915f1818255,0xa916a0574f74d7ed,0x62b522be36a87b5f,0x1a19e2ed23576a0f,0xd8b7f7eb0cd8b6bf,0x35ddafad7fec0362,0xdaead8b7f73332ee,0x60912040af8f20e6,0x6091204481838e73,0x4890306e9aef22e,0x1839e60af4caed0,0x304ea14eacdaac0b,0xaabbf757b0ae1d6f,0x4b62daebeacdcccc,0xbb0515f982448102,0x8ab0390711478257,0x3e2408944981c730,0x73048902078dd038,0xe60af4cd6f85d7c0,0x39e60af4ca91bc09,0xd41dd59b55817557,0x7fa7aafbd83e2275,0xd7d55db800005000,0xc0c0022453960567,0x90cc451806600101,0x6050006060015050,0x602c0acf2024049,0x1244f960182159e,0x4ac96020dc0cd02b,0xc702bbf02c2b0335,0x7dec13111aebc0cd]) = true := by decide +kernel
theorem c144 : R 144 8 (p [0x155555575316,0x987aa0a17130697f,0xa4bdd39a4b3d054a,0xd85c0a947aac2252,0x4f554b9b0abf70b8,0x9774b99cbeb28491,0xed8eec7763bb8ad1,0xe68db63bb1dd8eec,0xd75f7b22c496d734,0x44a4a44a444a4a44,0x4b7a5525ad292a,0x92ce895488089494,0x95493f4aac209234,0xa44a4a4aa5cda505,0x4a440440a814311,0x2c616726e2f1f11a,0xf9373ae4d62fafbc,0x48ebaf4440a81510,0x2a2222054a024afa,0x50b7502a050a95b,0x44440b4088150281,0xd40a881528ca0532,0xbf74a040a8881528,0x10203092ae266895,0xe389469899a27a9d,0x645899a2435d7800,0x606006000011352c,0xac5cd866410c0c0,0x20a2430308a8,0x6160182158e40303,0x4906160562e6c00,0x80b028a0b00ce2e6,0xc0cd02bc7028cf03,0x340f52ac8b603aeb,0xc0cd4a4a444a40a8,0x8151110012a68142,0xa53d2a9ca050a94b,0x4a4a4a4328150285,0x72948142a51d1111,0x290512893b4a012,0x1888650299002a88,0x480c266896058963,0xf89465899ba7a896,0x4588fd8775555555,0x869c857b89528755,0x55493fa7215ee24e,0xea9736b9bac34b9b,0x5cdb15f2ae6e9ad6,0x5a5cde2e9eb2af3e,0x97378ba7a5cdd123,0xbaf6f4e95e3af6d7,0x7ebdbeabdbd2bef6,0x988dd75e0002404,0x80090000626a5814,0x257360244a4dc048,0x900000202c00a0d,0x41a95357200d4049,0xd22a6ab9b2121425,0x73600c4581425736,0x5004848192ac4f2a,0xbc72a8ef2ae33603,0xf52adb7603aebcaa,0x4cc4891225786d50,0x9d13150a4bcac112,0xe5256bd312927129,0x2312744951256089,0x7275a9d1255aae6d,0x886560895cd93ed8,0xae72b6b15a955d3b,0x5f291f5e995dac37,0x2ab9f3ac439ac4f9,0xabc79abbfd3d57de,0xc1f119aebd236917]) = true := by decide +kernel
theorem c152 : R 152 8 (p [0x4aa,0x72954e52a9386949,0x4948150286252552,0x52522555d4444006,0x4ba55394a4a44444,0x44a4a0129489494,0x1412910101b26e4d,0xc605e23af26e7512,0xc8b137aebc282812,0xd2e6c329c8501daf,0x2141446490851064,0xb865182189608510,0x3a96a85104a4d490,0x9256a18778860260,0xc000888012809242,0x18009592a1204a34,0x8099acd6b366af1,0xdaa39dacd6bd62b6,0xddaaeae8b25e8a6f,0xd2c1a296ad14ad50,0xa6ed35e9ab4d1a58,0x29934bfa54b7a54a,0xfa16a953a2943a25,0xff6a92fa3068d148,0x9c55efae8dad15ef,0x9cee8b5a2d62fdfb,0xf58668ff471fdfab,0xbb5f5affd7fe26b5,0xd5a5252525252522,0x522220026ed2a9ca,0x5525ed29292902a0,0x50c40a9494025292,0xa936e94949481502,0x86026cd129282825,0x22020364dc77fe23,0xef26e4dcea259162,0x5f5d7d39a734e69c,0xd555050b989afa73,0x4e692d74e42dd0ae,0x72085734e69cd24f,0xeb085ba157ef9072,0xd5241c2d651cdeb,0x284920e0cd82eff8,0x3360aedf4f55f7b0,0x7c4b6bafa734e6aa,0xab0d5050b8753574,0xb9baf22526f4e692,0xf7554142e269eab0,0x99f2bfb135e5ed65,0x992ba79aba747bc,0xd5e3ae9e6ae9fab0,0xdd9162575d7b972e,0x5ce173757f7078a6,0x8dcb94cff9babfb8,0x299bc3e520777cc1,0x727335cdae9d736c,0x3723fb2de6cd5e3b,0x2dd76fa7aafbd83e,0x2535d7a225252525,0x25255265d1110013,0x26954e5292a92910,0x2a02054a4a012949,0x494941404a525252,0x540a18098f44040,0x6c9b8c0bc46fe4dc,0x9b9d44b22c49ebaf]) = true := by decide +kernel
theorem c160 : R 160 8 (p [0x4,0x440a81511111102a,0x501291d0285ba815,0x285521a22205a04,0x4a5b8502a0533752,0x82e1650ba0540a15,0x102a054a0ab9b044,0xa440a94081420309,0x47e266895e3894f1,0x899a2749d60f899a,0x2835d78006060000,0x11152c0ac5cd86,0x6410c0c000002ac0,0xc3b0431a48616018,0x2158e433003080b0,0x281a810616056612,0x82c032066815e381,0x4ef819a074b08d83,0xf2575e066d5539a7,0x35554142e0951dd3,0x9c2ca7a73586aa82,0x85ca2aa2fa73585c,0x85a5cde52d5cdd65,0x613b178cde2bc7e2,0x9ff5edb51f8b80d9,0x5ec1f13faebc888a,0x91522226660a455b,0x849551b9152aa33,0x22a4548899989b0a,0xa0aed5179152a2ae,0x48a81626ac54d855,0xcd498a8ae16c2a2b,0x85a18ec4592c4f92,0xbc7929fb603bf9e4,0xb80d846c1f9227b9,0x2a2b2a550a142564,0xc992bfb2aa279304,0xac1511b05d43ea1b,0x2a84aa85e4c92b26,0x9572d4ac56b15aa,0xe6e2c16ab9b3af9d,0x2d0c943e4af7278a,0x1f285b5e9c5db157,0x3fb54273589f3578,0xf3577fa5856bef60,0xf89dc4e6a0f505e6,0x671ce39998244812,0xaa0703c730e71e2a,0x3ce39c733048903,0x8078e61e2f933bc5,0x9be9ffce3253f79c,0x738c1138bdb0398c,0x67e3a52af6f00e71,0xcf3c593e85846078,0x9d6e9f14fb81e326,0x6f1e2ba75d3ae9f8,0xb0dd86ebe34f9a7b,0xd7c6c17e2bd34f5a,0x79f8ae9f8a78d86e,0x9dfe2be365bf15e9,0xa76df26bdb661b36,0xf8b2bd7b6e9b447a,0xf6d7b7a577e75b3a,0x3ae9d87eba72bbae,0x9d986cc328b922d7,0xc6c1766fa75d3a69,0xcf5f1a72d38ec4b0,0x2040816a05491235,0x40c1020588122448,0xd503048812ad62af,0x7d746440b13a1b52,0x355aaf2e2b58aa48,0xd52ab9f62dfdfac3,0x362dafcd7febeb5e,0xbb00d8b7f58b6bab]) = true := by decide +kernel
theorem c168 : R 168 8 (p [0xaaa,0xaa734e6a8285c4aa,0x77aaa734e6a8285c,0xb4e6973754b9b32,0xb9ba1354b9baf225,0x86f4e72ae6ea8d09,0x8abdb5f7cd5e3af6,0xd77ebdb5f7af6da0,0xecaf5f78aad75e14,0x140244a9cc329c85,0x5050512d2420240,0x48609821826081d0,0x4a07404915242424,0xa8609e2180240008,0x8818491820248a86,0x9c204a41094080,0x493159a566955e39,0x54f9b571195701c5,0x60f955d58912254d,0xe260d14a744b5422,0x54d6a675318982a5,0xb527893a2548e84a,0x898aa3b5d1b05c49,0x7fcaa89c4c1a2c37,0x61bb5a29136b44ec,0x67533a54e95fdac5,0xfbf7eb0cd40e9eff,0xbf5776bbb5ffb00c,0x546baba734e69cd3,0x9aaaa0a17314d74e,0x69cd79a7216e855f,0xde41a734e69cd79a,0xc216e85bb9069cd5,0x5a487e52daca124,0x9b83360bf2e0cd82,0xbb7e3d57dec1f14b,0xaebe9cd39aaaaaa0,0xa1704a99cce1621b,0x29eb095519d39ac3,0x554142e55617216b,0xce52df359584ec9e,0x3378a80f8af1d74e,0xd47e2e0361bb07c5,0x26baf72e5cb9c2e6,0xeafee0f1531b973e,0x70dd5fdc1c2b9bc3,0x7573690b82e579fe,0x78f961b925d96f36,0x6af1d96ebb766df5,0x5f7b07c51ebaf444,0xa4a4a4a4a4aa52fa,0x22200296d2a9ca52,0x55252205404a4a32,0xe528943e94954815,0x283129292902a050,0xc052ba520250364d,0xc605e27af26e4dcd,0x22583e28b5d7d555,0x55294ea8285c12a4,0xfac34e6bcd055218,0x5cac2670d612aa1b,0xaa734142afdf1496,0xb4e9f59584e924f8,0xe9e2ca3e29e7d3a7,0x8e95f7b07c50efb3]) = true := by decide +kernel
theorem c176 : R 176 8 (p [0x2aa9c,0xd39a734e5caf4ea8,0x285cc769d39a734e,0x69cd5050b95586b0,0x85ba152979071cd6,0x1ac216e855fbe41c,0x8277fa2f1d09253c,0x19b0581705ce7066,0xe9615afbd83e2d35,0xd7b972e5caf4f0b9,0xbb760c16e1b973e5,0xcddbb05ce1c37553,0x70609defc977fcae,0x7c946c179ac1763f,0xcd5dbe9eabef60f8,0xb3d75f555554e6b0,0xd390ab70eaa5e951,0x7554e6bcd390ab72,0xaaab0d617b4897a7,0xabcfacaf21579ef5,0x7ef9c6bca562ba7d,0x2ba75e3cd5dfae9d,0x856ba7d2c0f6098b,0x2da1664c9932b4ca,0xd33756dd32e4e915,0x4999543997a65699,0xbabc35b74cb95e1a,0xf4ce995ab56995b7,0x4cae6cee57abcf7a,0xf579ef7ca57a754a,0xf0ceae7d4ae7d796,0xbef5e5b60e6aefd8,0x1ed075e5b07d796b,0xef163aebeaaaaa9c,0xd5050b98a8fa734e,0x6951746550e16ab0,0x990a94712893caa3,0x215506260e1dde8b,0xb742493f0589f05d,0xf70576f058ffa7aa,0xfbd83e2c3751850a,0x142850a642990a24,0xa9fc2dd72bd30a1,0x5c855a148dd5cf85,0xb742ad0a66eaf0c,0x299326428902b4ee,0x6b64ad124573ebef,0x5cfbbfd73eeff9ab,0xbf5f7b41d73efbf1,0x5fb0ec4891226889,0x3ac371305ac91225,0x4f624eb0dc4c12b2,0x4a89a2c3761b95a2,0x5449dae8b5a256ad,0x153b955f189e2d76,0xb2afefd619b2ad7e,0x6bbb5f5b2afeaffd,0x806cab5d5a222222,0x5252525220029ed2,0x912a9292a9ca2022,0x5525255394404440,0x44aac2955e502a19,0xc4a40a941894167,0x26e2f1f176f9d726,0xe4d62fb04c55ebaf]) = true := by decide +kernel
theorem c184 : R 184 8 (p [0x16ad7ab5,0xead7b856dd7ab52a,0x97adaacd6bd5b75e,0xf95b75ead4ab72ad,0x5fbe5c2b70bdca89,0xbcaf5eafdd2af2de,0xbd5e7bd5fda5e2f5,0x79e958b03f4e95e3,0xcd5dfb03fab03f4b,0x3d8262eb5d78912,0x244a53a744910354,0xac112e573ebd3122,0x529d3a24a8172b9f,0x2b044b95cfaf4ce9,0x53a24a812b044b94,0xa7b34a85095e297c,0x9552b9f2ab9f3abc,0x35efb13d7bebc762,0xdaedf4f55efb07d7,0x46baf5efaaed2902,0xa22220540a16ea22,0x2012add2902d3945,0x59a500940a8142a2,0xaad10285040a8815,0x10280944328650ca,0x50124050f5e8080,0xc266896058960589,0x5db899ba7a896c58,0xb9d75e948b5116a2,0x2221940a8810aaf4,0xa4a47a9409516a2a,0xad102ad45af4116a,0x221940a88088b501,0x116ad5e1a050128b,0x4392cd4ac0b4af43,0x9abb74bd52cd4abe,0xf171aebc08102050,0x818a440814204891,0x306a952a45a9102,0x457c60574e78f432,0x5091aa8554f15491,0x5f1a9551ae8feae8,0xde6ec5b629aeed7d,0x6bff601ae8d756ba,0x3fb55554e69cd505,0x5b87554f555e69cd,0x79a0ab72a9cd39aa,0xc216b29eaf3e9ce7,0x1af2f6bce71a4a4a,0xb5d3e95d3af1d7b6,0xbb75d3e95d3e95f7,0xb07c5b6baf3264c9,0x95a656e133756993,0xa4554664cbd5ab70,0x99bab6e993a45786,0xb4cadc265cad32b9,0xb3a65eaf3ccb97a7,0x8b3294b067573ea5,0x7467574ea5797357,0x96bc766faedf4f55,0xe5aa7d796d8b16ba,0xebf20e41c8399877,0x881c82ed36e1e41,0x3aa97c824552606a,0xe2a3f0ee0102a7f0,0x306a8912052a6070,0xf0674a9d2246afda,0xac33aac33fabf35d,0xdafad7fec03aacc7]) = true := by decide +kernel
theorem c192 : R 192 8 (p [0x10523241482905,0x20b0b588b013374b,0xc1202404809012,0x2a44588b1160246a,0x960182c048901222,0x6022588898980963,0x17132923ac510c04,0x84919a466915e391,0x5dbb1eaa583e4669,0x15d58102040b122a,0x48915f181820559e,0x58912356a910255,0x48e452be46a815d3,0x9102c58b13d5b15e,0x5b162a54915f1955,0xcffdfbf5937f57e6,0xbbb5f5affd807f7e,0x8c4d756142850b74,0x2853264c85120559,0xe142a90cc854ad99,0xae6e895cf850a14,0xc995fbe13215cdd6,0x538902f42993d385,0x1214e92bc495563a,0xe7e6ae7d76eb9f5e,0x3e9eabef60fae7e6,0x8c1d75e444444414,0x80b4315212c4548a,0x911105233044ab01,0x22220a415898a909,0x6220a4146933124a,0xc59cb794f11e6025,0x60c99b2578f2576e,0xbe7eb25596c583f2,0x66c96bd89122449d,0x3a77089825489512,0xb9f12ac71294e9dc,0x225c9522b9f2b044,0x9d51f9dc225c954a,0xb951297ca572c58a,0x14be54af0d4ae8d4,0xc152bdf9abdf5e3c,0xd5dbe9eabdf561af,0xbd83ebdf6bd9605b,0xa4042dd20a414829,0x565a4158c9012c0,0x3048081aa4048091,0x5202c4480b11202c,0x4896164292c6024,0x48a0980896202c4,0xc4c507bb26866233,0x48cd22c0b22c0b92,0xbb7d3d48b6dc8aea,0xc0c1035408142064,0x8122050ae9c0c155,0xfbd6c0c123540d55,0x5b81557812356a91,0x2a7f92848a19204,0xf867b74324b16448,0xfdfac33619fd619f,0xd5f9aeed7d6bff5f,0xf8bed7568b516a22,0x22221940a8810abf,0x4ca8b502adba0951,0x6a2220545a81516d,0x22d440a86502a20,0x222d40a075116ad3,0xc9a050128b4392e9,0x4ac0b4ba68aefd2f,0x54ba52afbc5debaf]) = true := by decide +kernel
theorem c200 : R 200 8 (p [0x3a756167529d,0x4ab9f3b058a9583a,0xbdce9d82b9f62aaf,0x42754f6755cec373,0xaba76296f4539d62,0x950a5627ab62bdf4,0x3552ab8d8b1fbf7e,0xb91feafcd776bebf,0xbf57fec03199aead,0x292911292abca225,0x2522002c1d2a92a9,0x2a2aac312912929,0x2a9ca25062252556,0x14aac2954e502a2c,0xc300ea20220540a,0x189404c3c9b8fcbc,0x5dbe4dceb9357dec,0x13193aebeaaa95ff,0x5554156e2bed5ef5,0x5e6a9cf90b4967c4,0x51d552bcdcd539f2,0xca70aaefc575bdac,0xa0a7a77b94adf4a4,0xbf9b366aede6af1f,0x4f59b357dec13191,0xaebd111111292929,0x2abca2002b9d2912,0xa910111292a9ca20,0x2220220543218948,0x1532860250b39371,0x78f8bb7ceb93726b,0x17d82631f5d7d555,0x539a7354156e1d57,0x1d2b7eabcd39aa7a,0xb50f9aa734e6a9ea,0x58d13e76bcd797ab,0xcf7abfb7b487cd25,0x624bb5d3cd5d3af1,0xe6aedd74eadb5d3f,0x55f7b07c636ecbc8,0x39073330ee21038b,0xa7c82455af9040d5,0xc8398760ae7c8810,0x38244814a070f8e7,0x4a9d4246aaeeeaae,0xeeaaeefeafcd776b,0xbb5ffb00eaaeacc9,0x932656995a656dd3,0x374e9156b9932f4c,0xad33756dd3374e99,0x5ab56dd32b6e995c,0xd9dcaf5eb97abcf7,0xbe52bd3ab9f52757,0x4ea55a6bcbd2bcb5,0xe3cd5dfb03faaf2d,0x826bcbd23175d7e6,0x6666253a440d5030,0x71cf15e9e666093a,0x40b903071ce625c,0x238060e394a940a1,0x72078e7942a40ae9,0xd2af0d7c7a57c6bc,0x762daedd7c6c2b5f,0x7b07d746d0b5f1e9]) = true := by decide +kernel
theorem c208 : R 208 8 (p [0x2aa9cd39aaaa,0xa6704ad0e9ce165,0x3d39aaac2e68299c,0xaa735856af0eb0e7,0x1a7358682d2e6f29,0x69fceb2b09d267f1,0xd3c5947c74af6d76,0xfc74afbd83e3475d,0x7a2252054440a814,0x2acfd11100967694,0x15ca0540a1515de8,0x814cafdd0102a520,0x5a4dba2cdd280493,0x1ed102a0540a0251,0xca2ccd02995fd80,0x9258ba1fbd010189,0x9626689605895978,0x95db899ba7a896db,0x8d0d75e142857216,0xe850a642990a250a,0xcac2b95fdb29c2dd,0xa1560614cafef08,0x5121550615c855cd,0xe559385c225646d5,0x7c6642afdccafec2,0x890b94fd6162965c,0x4c5263b2be6cd605,0xb2bd63ecaf5dbe9e,0xacaf6db8cfd75e00,0x14198b1b000c0cc8,0x2004441814158e43,0x3015d604048b0303,0x29c850505119263d,0x80292c812ee58078,0x8009012404962e58,0x789f7c080980b13,0xc0b02c0ac4c0aedc,0xcdd3d57dec1f02c,0x3bccc739060b70f3,0x4e01020720e39c7,0x3987700810307320,0xb95e9e393be71c91,0x5e1815f18952b814,0xc7a5cc0f1bb87db3,0x1953a448d5627d5,0x63fd5587cd5dbe9e,0xabef60fd561de41c,0x8399987710813abc,0xbc82057479040d5c,0x8390609dc02040e0,0x91205281c3e99d2a,0x75091abf6afdabf5,0x7c7f5776beb5ffb0,0xeaaeaf333330489,0x206a81838e60af4,0xf20e660912040b90,0x3071ce60912040b9,0x3071c9f3f24e018,0x39e4aa90304eb10e,0xacdaabc7aae73d2c,0x2b5f7b07d746bafa,0xb342828282828280,0x4d610ca724f61481,0xd03a0940e82503a0,0x252ae7c30ec12430,0xa48ea1057d806614,0x10000090c2020e02,0x253c548081d2e43,0x350cd42bc79abb74,0x3d50cd62c1342bab]) = true := by decide +kernel
theorem c216 : R 216 8 (p [0x641c838,0xba7c82460ad9d6c7,0x9073330ec15e5a10,0x2c83cc3b844081c1,0x2240a5038a4e953a,0x848d5fb57ed5619f,0xd5f9af7d88ebff60,0x1d55d5b522d50b54,0x246aae8d696858a1,0x52462af8c8c18a45,0xab552d62d56ab5f5,0xd1ad6e2b5628136b,0x15746d579715ac55,0x2ba38aba36ab9f5e,0xbaffd936c9bfabf3,0x5ffafad7aebff5eb,0xaffd7aebabaaaaaa,0xa17316374e5cd2b,0xfe82dd0b94e6a94a,0x6169317906ab0d61,0xb742acff20e4140,0x7d650926fc19b058,0x170576f066e9eac9,0x369d8d8d75ee5cb9,0x73e5cddbb060b70d,0xcb9f2e6edd82e70a,0x97eea65d30f0515e,0xe501660be259f5cf,0x936d82ec9360bb68,0xe6aedd927d5926d3,0xb1afaebd02d3940a,0x94948169ca050b75,0x16ae9400498f6888,0x88150285ba881502,0x990263da050a8b51,0xca0205440a88140,0x4a21943286502809,0x20288080c266899a,0x258162576e266e9e,0xa2582635b5d78505,0x65390a0ca721990,0x428288c931ec3030,0x3030333886641012,0x1840498f65804330,0x15f6040488300049,0x260c80800901240,0x4909010c3ff81013,0x19a06681605815d,0xb819ba7aafbd83e0,0x5757998b53cc5d3e,0x4158db70d69f8b4b,0x63de4182b0757be0,0x1567aadc0e2a3c4a,0x96d49e0532697f02,0x8abc12c375a3ad0c,0xd559dacac0af8f2,0x9fecc0e5e72cd94,0x7c9aff7efd619fd6,0x29fdfabbb5f5affd,0x8063575d5a225252,0x225255614444005a,0x3a55394a4aa4aa57,0x9a205404a4a4aac2,0x8652831292929128,0x3112ab0a05459986,0x943fba0250134f,0x34e328f34e2edf34,0xe695f7b07c696baf]) = true := by decide +kernel
theorem c224 : R 224 8 (p [0x5ab,0x5ead7ab6eaf0dee1,0x5b7579eb8f7ab52a,0x97adad5d6bd5af7c,0xadbaf56a55b956af,0xddee1cab9b7b9516,0x795ebd5fba55e5bd,0x7abcf7abfb4bc58a,0xe4d2b1607e9d2bc7,0x9abbf607f5607e96,0x7b04c6debaf0b76,0xeae3c2850a14299b,0xabc30a742dd0a142,0x855b7578614e8164,0x1850ab42990a7429,0x932642897ab569d5,0xa748ae7d8d6b9f63,0x5ae7d78ec6b5dfaf,0x2e05eb9f6098d9d9,0xc78e60af4f20e3b4,0xf209d5e5e4102b8b,0x3540c1ab90720b9,0xccc72770881cc3b8,0x4081c12240b25c0,0xe373ce953a448d56,0x49d5649d5619cd5d,0xbbfefab24da77557,0x578e60af4f20e41c,0x838ba7c824570f90,0x40c1ab9073330ec1,0xf38840b20f30ee11,0x207048902940e29,0x3a54ea12355a6f55,0xa6f5578ed375dfaf,0x7db4ebef609d55d5,0xe418398771a81cc3,0xb804081c838ba7ce,0x22573f8b8302be30,0x2b7f035720891206,0x881c40f9d2a75a91,0xabf6afdabf587ec5,0x35ddafad7fec03aa,0xbabc82ed36e1e413,0xabcbc82456f606ae,0x41839904ee110398,0x7700810382448164,0xb81c6e79d2a74891,0xabf6afdaac33fabf,0x37fdafad7fec03aa,0xbabccc82ba7a38d5,0xe2d4f3174f90561,0x7805081c13440d10,0x39044b0de8addc0d,0x56ab7302be3c8281,0xba2d68b58ac3ffbf,0x5866c3f5f9b0ffea,0xeed7d6bff601b0fd,0x75674ed13a760af2,0xdac95a79d4a752ae,0x7cec1632509da276,0x8b0de8adbdad16a7,0x58a05d2a14abcb6a,0xba38ab6b42bdf4bc,0x5aed60daeed776cf,0xffabf360dafad836,0xbbb5ffb00d836bab]) = true := by decide +kernel
theorem c232 : R 232 3 (p [0x15554e5cd39a72e,0x57a754142e63b4ea,0x9cd39a7354142e55,0x5610b49c3c835586,0xb085ba157ef90720,0xa08eb284938e0cd8,0x2c0b82bb783374f5,0x5f7b07c706baf0a1,0x42850a14c99ba66e,0x8572240ae2c2850a,0x14c99ba66e857224,0xc850a64299ba15c8,0x90af42995e785f29,0x429d52260955cfae,0x7d7deb9f5e3ae7d7,0x6ec0feabcb60fae7,0xd7de37f5d7993264,0xcbd32b4cdd5e1adb,0xa66eaf0d71e948ae,0x1cc997a65699bab6,0xe99ba74cad5ab6e9,0x95b74cae6d786c57,0x3b95ebd72f579ef7,0xca57a7573ea4eae9,0xd4ae5d796bef5e5a,0xf1e6aefd81fd5796,0xbef5e5afbc6eebaf]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (cs c0) (A (cs c8) (cs c16))) (A (A (cs c24) (cs c32)) (A (cs c40) (cs c48)))) (A (A (A (cs c56) (cs c64)) (A (cs c72) (cs c80))) (A (A (cs c88) (cs c96)) (A (cs c104) (cs c112))))) (A (A (A (cs c120) (A (cs c128) (cs c136))) (A (A (cs c144) (cs c152)) (A (cs c160) (cs c168)))) (A (A (A (cs c176) (cs c184)) (A (cs c192) (cs c200))) (A (A (cs c208) (cs c216)) (A (cs c224) (cs c232))))))
end Cp11u2d2
namespace Cp11u2d1
def R := chunk book p11u2d1 p11u2d2 235 10
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d1 i n := chunkSafe Cp11u2d2.safe ok
theorem c0 : R 0 8 (p [0x1cb9727cee4f,0x9dcb9c275f7502e0,0xc14cb727cee4f9dc,0xb91f33afba817560,0xa3da59b93e75e750,0xf727ce8f68f6bce8,0xf63de8a69aec462f,0xe8f67de8f68de8de,0xd2e8c734f6da5c7a,0xda5cf2f4f5403433,0x73b51f69b1e74833,0xe34833e34833e348,0x346b3e31e31df1db,0x4231d71d31cf1cb4,0x831c74831c31bf48,0x31bb1b71b31af1ab,0x1a71a319f48319b1,0x9748346b19318f18,0xb18718317f4834b3,0x15f4231434834230,0xfb0a342349b17b17,0x7d3a749edcd3d3d3,0xd500d09f4e902f3c,0x3f3e4ebcebcebd2e,0xfc9f39d7f940b40b,0x3bb3df17316ff275,0xe977e4f9cebfca41,0xa059ddf947b4d7f2,0x2d68f7e539d1ec59,0xd1ed08c58cebd2ed,0x20d2cc57d08cebd2,0xcd08c27d7ad00e69,0xedcd3d35eb4035eb,0x43f40340302b3c3e,0x3c4eeceeceef8a11,0x9efa179f98ad9fba,0x15f13e74ef667157,0x3bb3bbe28462a67e,0xe29e7ee857c4f9cf,0xbcfbd08cfbc52cfb,0xd14d32cfbc51d08c,0x50d08d0bd2cd3bd0,0xbc26d14d26d08c4f,0xdaef4e93db9a7a6d,0x7687e80684e04ea3,0xed77a7cf93af3af3,0xaf4bbf27ce75fe50,0x2cf8ceecf7c4ec4d,0xfc9d7899f93e73af,0xf290625e257e51ed,0x35fc9f3a3df91274,0xe747b12347b4834b,0x311f11b3af4bb483,0x3af4b342f4b34ef4,0x230975eb9b34f6e6,0x9e5af588baf5f540,0x34330233c33b33b3,0x44b3b34233df3df3,0xb342f3b71133f342,0xb3b33e749b66710f,0x3b34233b33df3b33,0xf33b33f34cb3b33e,0x749b6674f310b3df,0x4c310746f3f342b4,0xc310349b0ff4230f,0xb42342f4233f349b,0x4234b349b6673eb4,0x9b49b66b40359759,0x79a7a6806a36cd68,0x66026786cd68068d,0xe1ee90e76e7d61e6,0x7d69a676ebae7d67,0x6e7d676e1de1d61c,0xe1c61be1b69a676e,0x8d61ae1a619e1961,0x8e18617eaae8de7c,0xe7d617616e8de166,0x15e15614e90e9761,0x4613e13612e7d693,0x6937366cd3db9a79,0x7a7a849847a01a21,0x8079e3b9d845b5da,0x2fb35843b25841b2,0x5bb9a2f9df83f9df,0xb25b0383d83ba2fc,0xd07306f06b067063,0x5f05b3c305744f0,0x539a09eb4e09608e,0x8607e076786e76a,0x3ec97340dc0cc0bc,0xac09d47c08cf0c0,0x7e680d80b8099e18,0x79e3805cd007003]) = true := by decide +kernel
theorem c8 : R 8 8 (p [0x174f9ee,0xa35ddba81f74f5ee,0x9ebdd3b330b30740,0xb4d7ba7ce6065ff7,0x4f9ceccbeeea3597,0xbdd2f3ba7ae8d68d,0x676774b2d15d02cf,0x5d02c87d02c70c6f,0xd02c54c4bcecc34e,0x6cd41f41f9a83f34,0xf2f4f540359f05f3,0xc383060c1e3c4ecc,0xecead52efaa85704,0xf9d0ad99e0c13bbe,0x276676754f9d0af8,0x94d9d9929d5ab548,0x5e0a6b8d79dd9fb8,0x95d542b3bb2eb3f3,0xcfaa9967be5ce8b,0xf3517cf6e69e5e9e,0xa8068660b67868bf,0x35c9f3b93e772e5c,0xb9c2e6edd8304b8d,0xc9f396f96db93e7f,0x25aee4f9cf5cb4ee,0xa35b92cf73e5c9eb,0xdd2cbaa7ce857870,0x9eb92790dc11abf2,0x29fe4ecc32d0ae6a,0x15a0fa15a49cd3cb,0xd3d500d0cc15d13f,0xe1c3851ef0f94d3,0xc27ce81e8afc512c,0xb1f0e12c3c3e555f,0x9f3a07a2bf1c28f,0x6aaeaae81e8f7c51,0xec69d1ecfbd1ed03,0xd1ad1ecaff8a65a3,0xda77a79863b99cd9,0xa7b6e66797a7ab99,0xcd40342704b3c3c3,0x8709f3e13e7f275f,0xe70a07a05f12bb2b,0x7c256655e55784f9,0xca9ca8f0f9c253e8,0x165378579ca5d43d,0x99f08b5949947e13,0xe747b5575574e747,0xb23f21347b1a319f,0xf27dfe449c42c30e,0x6cd9a7b651650f35,0x56f4b0ba01a19823,0x9e1ddbb76ea07dd3,0xd73d73d746bba7ce,0x7667ee50776ea41d,0xd3d73d73d746bba7,0xce7667ae81e9cebc,0xeacea1e766bce906,0x3369ce7ae8d69ce9,0x668469ce7be7d676,0x685697e936e6f366,0xa0fb9b9e5a01a8dc,0x37a19b9bcd0433c3,0x47b27f47b3e73af3,0xe747b3af46b47b3a,0xf4e740b3ef27b277,0x27326f26b2673af3,0xe726325f3af25b3a,0xf25740b25324f47b,0x24b47b16b2472434,0x7b3e747b47b23f5e,0x756750f20f47b1ef,0x19747b3ef47b4c30,0xbb9b3669ed91d91b,0xcd9ba7aa01a4f81f,0x9e1c183060a35f18,0x276646754fdc8bea,0xa15c13e722b66782,0x44f0488e09d990fd,0x521baa42f04f9f89,0x99d9907a29a6bb1,0x18c18b38a5891d54,0xcb20b2072031ff10,0x70b7aa8563f63ef3,0x66cd41f9a7a7a50f,0xd00d0cc0ecf0e6cd]) = true := by decide +kernel
theorem c16 : R 16 8 (p [0xba7cf751ad03d3,0x5ee9f39f19cfdd3e,0x73df45faabaf76ea,0x7dd3d7ba7367ae8,0xd6a1e7675575cdbe,0xe9f1dd3d7ba76775,0x15d02cf5d02c8cd0,0x2cf8d02cf7cf8cec,0xcedd26e6a4dcd9a7,0xb734f2f4a8da4da1,0x38419e1c13e7827c,0xe7769af04f9cf7d2,0xce09f39dba87d55d,0x78299704e5f8a77c,0x142b3b349b827275,0x517eaaebd542b45f,0x36b8268704c7cc2e,0xac144b2bb3f727b3,0xf7823ae7be7e67be,0x76e76e8bf3517e6c,0xd3db9a797a7aa01a,0x19a2f9df9c79c59c,0x3a159c19bf9bdaeb,0x9b39a599f99598d9,0x8397797196395b94,0x193b917a658e98b9,0x8ad89d889877fdfb,0xf511fea039e79ffa,0x9a0b83f9dfb972e,0x5cb94bb727ce6ee6,0xe785cdd36f826d66,0xcee4f9cf9cceccdd,0xcdd3172f782e4b3f,0x953951dd26325f8,0x244ee70aab9b19af,0xdd46b35b3578242e,0x6a669e39e2de2ae2,0x6e21e1d7366cd41f,0x9a797366e9ea8068,0x660e6786e4f9dc9f,0x3b972e5ce17376ec,0x182697e52cdc9f3d,0xd50f727cf04d1dc9,0xf3b93e73e7f2e6ed,0xd82e70e1ba75f05c,0x8e5f93bbf27661ce,0x857350ae6a159eda,0x65cdd287e8068660,0xde787e7c9d7f93af,0xf275e9a7e4f9d02c,0xf8ceecd0ccfccecc,0xdfcf93e74d34832f,0x33bbf2587e4ccd55,0xfca6ba4192d9118f,0x9a419d79dd9d7a41,0x8dda41ab39dda159,0xd7997a11871cd9b3,0x4f6e69e5e9eb366a,0x1a138359e1b93e7,0x727cee5cb97385cd,0xdbb060995b94d772,0x7ce7ae64ee4f9f89,0x91b93e772e7c9f3a,0x699ebdde2e70e1ba,0x75f04ebc71fcf1f2,0x7661be857a50af4a,0x15e99a797a74a01a,0x198339e1ddbb76ea,0x79eb9eb9eb9eba3,0x5dd3e73b331f31bb,0xa62f7520cf5cf5d1,0xad1aceccf5d03ca7,0xcf5c95cf5d1aeea6,0xb9d9dd4834834831,0xbb4834b34234833d,0xf0d73b34cb31330f,0x9b3669edcd3cbd3d,0x500d0ce6cd0633c3]) = true := by decide +kernel
theorem c24 : R 24 2 (p [0x393a,0xb727cfe52cdc9f3d,0xd3a7ba8d70517dc9,0xf3b93e73e772e4f9,0xf0b9bb760c139772,0xe7cb9bb760b9c386,0xe93fc1723cfe78f9,0x3b30f742b9a85735,0xad07e69e5e9ea80,0x6866116786e4f9dc,0x9f3b94d7727ce7ae,0x746e4f9cf7d17dc9,0xf3b972e5cf93e74d,0x340fba737c609c9b,0x973e5c9ebdde2e70,0xe1ba75f04ebcf8fc,0xf1f27be1e6857350,0xae6a159edcd3cb4e,0xf8434034330873c3]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (cs c0) (cs c8)) (A (cs c16) (cs c24)))
end Cp11u2d1
namespace Cp11u2d0
def R := chunk book p11u2d0 p11u2d1 26 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d0 i n := chunkSafe Cp11u2d1.safe ok
theorem c0 : R 0 1 (p [0x1,0x45c33d1b64747c31,0xc2f0beb0c2d8570a,0x613c258470860fc1,0xd8370660bc158270,0x4607c0d81702603c,0x58079b3668979a2,0x1f4f517e3bc0187f]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp11u2d0
theorem close11u2 : ¬Possible full target (MorningSuffix.rootState 11 2) := Cp11u2d0.safe 0 _ (by decide +kernel)
end ExactFront

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness14 : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [0, 11]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 14]⟩, ⟨.not, [13]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [15, 16]⟩, ⟨.and, [17, 18]⟩], 19⟩
theorem upper14 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (1528258993311474272 : ℕ).testBit (tableIndex x)) 14 :=
  ⟨witness14, by simp [witness14, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_127826__k14

open PEqualNP.Outside.V_meta_127826__k14 in
theorem PEqualNP.Outside.V_meta_127826__k14 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1528258993311474272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1528258993311474272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t) := by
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
