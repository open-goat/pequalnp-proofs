import PEqualNP.Defs


namespace PEqualNP.Outside.V_meta_133832__k13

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
def full : Nat := 18446744073709551615
def target : Nat := 15626911199923260416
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
def rows (w : Nat) := grid 128 * clip w
def diagonal (w : Nat) := (grid 127 * clip w) &&& grid 128
def cols (w : Nat) := diagonal w * full
private theorem clipBound (w : Nat) : clip w < 2^64 := Nat.and_lt_two_pow w (by decide)
private theorem clipBit (w r : Nat) (hr : r<64) : (clip w).testBit r = w.testBit r := by
  have f : full.testBit r = true := by rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hr]
  simp [clip,Nat.testBit_and,f]
theorem diagonal_eq (w : Nat) : diagonal w = tile 128 (fun q=> if (clip w).testBit q then 1 else 0) 64 := by
  apply Nat.eq_of_testBit_eq
  intro j
  let q:=j/128
  let p:=j % 128
  have hp : p<128 := Nat.mod_lt _ (by decide)
  have pos : 128*q+p=j := by dsimp [q,p];omega
  simp only [diagonal,grid,tileMul,Nat.one_mul,Nat.testBit_and]
  rw [←pos,tileBit 128 (fun _=>1) (by intro; decide) 64 q p hp,
    tileBit 128 (fun t => if (clip w).testBit t then 1 else 0) (by intro t;split <;> decide) 64 q p hp]
  by_cases hq : q<64
  · by_cases z : p=0
    · rw [z]
      have align : 128*q+0 = 127*q+q := by omega
      rw [align,tileBit 127 (fun _=>clip w) (by intro; exact lt_trans (clipBound w) (by decide)) 64 q q (by omega)]
      cases h : (clip w).testBit q <;> simp [hq,h]
    · have one : (1 : Nat).testBit p = false := Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
      cases h : (clip w).testBit q <;> simp [hq,h,one]
  · simp [hq]
theorem rows_eq (w : Nat) : rows w = tile 128 (fun _=>clip w) 64 := by simp [rows,grid,tileMul]
theorem cols_eq (w : Nat) : cols w = tile 128 (fun q=> if (clip w).testBit q then full else 0) 64 := by
  rw [cols,diagonal_eq,tileMul]
  congr 1
  funext q
  split <;> simp
end MorningSuffix.Matrix
namespace MorningSuffix.Matrix
open SixInputPrefix
def sparseTarget := rows target &&& cols (full ^^^ target)
def bad (mono : Bool) : List Nat → Nat
  | [] => 0
  | w::ws => failureMask mono (rows w) (cols w) ||| bad mono ws
def cuts (mono : Bool) (ws : List Nat) : Bool := (sparseTarget &&& bad mono ws) != sparseTarget
private theorem rbit (w q p : Nat) (hq : q<64) (hp : p<128) :
    (rows w).testBit (128*q+p) = (clip w).testBit p := by
  rw [rows_eq,tileBit 128 (fun _=>clip w) (by intro;exact lt_trans (clipBound _) (by decide)) 64 q p hp]
  simp [hq]
private theorem cbit (w q p : Nat) (hq : q<64) (hp : p<64) :
    (cols w).testBit (128*q+p) = w.testBit q := by
  rw [cols_eq,tileBit 128 (fun t=>if (clip w).testBit t then full else 0) (by intro;split <;> decide) 64 q p (by omega),clipBit _ _ hq]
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
  let q:=j/128
  let p:=j % 128
  have hp0 : p<128 := Nat.mod_lt _ (by decide)
  have eq : 128*q+p=j := by dsimp [q,p];omega
  have hit := h.1
  rw [←eq,sparseTarget,Nat.testBit_and,Bool.and_eq_true_iff] at hit
  have raw := hit.1
  rw [rows_eq,tileBit 128 _ (by intro; exact lt_trans (clipBound _) (by decide)) 64 q p hp0,Bool.and_eq_true_iff,decide_eq_true_eq] at raw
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
def pairTargets := rows full &&& (rows target ^^^ cols target)
def difTable (ws : List Nat) := ws.map (fun w => (w,rows w ^^^ cols w))
def except (i : Nat) (ds : List (Nat × Nat)) : Nat :=
  ds.foldr (fun p acc => if p.1 = i then acc else p.2 ||| acc) 0
def sensitive (ds : List (Nat × Nat)) (i : Nat) :=
  collapse 128 6 (pairTargets ^^^ (pairTargets &&& except i ds)) &&& full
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
  have atBit (v : Nat) : (rows v).testBit (128*q+r)=v.testBit r ∧ (cols v).testBit (128*q+r)=v.testBit q := by
    have bound (n : Nat) : clip n < 2^64 := Nat.and_lt_two_pow _ (by decide)
    constructor
    · rw [rows_eq,tileBit 128 _ (by intro;exact lt_trans (bound _) (by decide)) 64 q r (by omega)]
      simp [hq,clip,Nat.testBit_and,hit.2]
    · rw [cols_eq,tileBit 128 _ (by intro;split <;> decide) 64 q r (by omega)]
      cases e : v.testBit q <;> simp [hq,clip,Nat.testBit_and,e,(dom q).mpr hq,hit.2]
  have good : pairTargets.testBit (128*q+r) = true ∧ (except w (difTable ws)).testBit (128*q+r) = false := by
    rw [Nat.testBit_xor,Nat.testBit_and] at yes
    cases a : pairTargets.testBit (128*q+r) <;> cases b : (except w (difTable ws)).testBit (128*q+r) <;> simp_all
  have yesPair := good.1
  simp only [pairTargets,Nat.testBit_and,Nat.testBit_xor,(atBit full).1,(atBit target).1,(atBit target).2,hit.2,Bool.true_and] at yesPair
  refine ⟨hit.2,q,(dom q).mpr hq,?_,?_⟩
  · intro eq; simp [eq] at yesPair
  · intro v hv ne
    have inside : (v,rows v ^^^ cols v)∈difTable ws :=
      List.mem_map.mpr ⟨v,List.mem_toFinset.mp hv,rfl⟩
    by_contra diff
    have d : (rows v ^^^ cols v).testBit (128*q+r) = true := by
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
  decide (ws.Nodup ∧ vs.Nodup ∧ budget+2 < ws.length+vs.length) &&
    vs.all (fun i => ws.contains i) &&
    (let diffs := difTable ws
     let sensors := vs.map (fun w => (w,sensitive diffs w))
     sensors.all (fun a => sensors.all (fun b => decide (b.1 ≤ a.1) || sensorEdge a b)))
theorem matrixClique_sound {s : State} {vs : List Nat}
    (pass : matrixClique s.words vs s.bin = true) : ¬Possible full target s := by
  simp only [matrixClique,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem,
    Bool.or_eq_true] at pass
  obtain ⟨⟨⟨nd,nv,high⟩,included⟩,covered⟩ := pass
  rintro ⟨b,u,hb,hu,run⟩
  obtain ⟨m,⟨c,small,proper⟩,fit⟩ := run.binRun.color
  have distinct {i j : Nat} (hi : i ∈ vs) (hj : j ∈ vs) (lt : i < j) : c i ≠ c j := by
    have get (k : Nat) (hk : k ∈ vs) :
        (k,sensitive (difTable s.words) k) ∈ vs.map (fun w => (w,sensitive (difTable s.words) w)) :=
      List.mem_map.mpr ⟨k,hk,rfl⟩
    have clause := covered _ (get i hi) _ (get j hj)
    have edge := matrixEdge_sound (Nat.ne_of_lt lt) (clause.resolve_left (Nat.not_le.mpr lt))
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
  decide (vs ≠ [] ∧ ws.Nodup ∧ vs.Nodup ∧ budget+1 < ws.length+vs.length) &&
    vs.all (fun i => ws.contains i) &&
    (let ds := difTable ws
     let sensors := vs.map (fun w => (w,sensitive ds w))
     sensors.all (fun a => bothSigns a.1 a.2 &&
       sensors.all (fun b => decide (b.1 ≤ a.1) || sensorEdge a b)))
theorem binateClique_false {s : State} {vs : List Nat} {b m : Nat} {c : Nat → Nat}
    (bfit : b≤s.bin)
    (small : ∀ i∈s.words.toFinset, c i < m)
    (proper : ∀ i∈s.words.toFinset, ∀ j∈s.words.toFinset, Clash full target s.words.toFinset i j → c i ≠ c j)
    (marked : ∀ i∈s.words.toFinset, (∃ r q, Sense full target s.words.toFinset i r ∧
       Sense full target s.words.toFinset i q ∧ target.testBit r=target.testBit q ∧ i.testBit r ≠ i.testBit q) → 0<c i)
    (fit : m+s.words.toFinset.card≤b+2) (pass : binateClique s.words vs s.bin=true) : False := by
  simp only [binateClique,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem,
    Bool.or_eq_true] at pass
  obtain ⟨⟨⟨notEmpty,nd,nv,high⟩,included⟩,covered⟩ := pass
  have get (k : Nat) (hk : k∈vs) :
      (k,sensitive (difTable s.words) k) ∈ vs.map (fun w => (w,sensitive (difTable s.words) w)) :=
    List.mem_map.mpr ⟨k,hk,rfl⟩
  have used (i : Nat) (hi : i∈vs) : 0<c i :=
    marked _ (List.mem_toFinset.mpr (included _ hi)) (bothSigns_sound (covered _ (get _ hi)).1)
  have distinct {i j : Nat} (hi : i∈vs) (hj : j∈vs) (lt : i<j) : c i ≠ c j := by
    have clause := (covered _ (get i hi)).2 _ (get j hj)
    have edge := matrixEdge_sound (Nat.ne_of_lt lt) (clause.resolve_left (Nat.not_le.mpr lt))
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
  let nd := decide ws.Nodup
  pairs.filterMap fun k =>
    if nd && decide (bin+1<count tail.length a.1 b.1 k.1 k.2) then none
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
    rw [childSize (of_decide_eq_true nd) ha hb fresh ka kb (inv==0)] at card
    have greater := of_decide_eq_true large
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
    chainB full s.words (rs.headD 0) rs.tail && decide (2^s.inv ≤ successiveDrops target (rs.headD 0) rs.tail)
theorem packedHint_sound {s : State} {code : Nat} (pass : packedHint s code = true) : ¬Possible full target s := by
  unfold packedHint at pass
  split at pass
  · exact Matrix.matrixClique_sound pass
  · split at pass
    · exact Matrix.binateClique_sound pass
    · rintro ⟨b,u,_,ufit,run⟩
      obtain ⟨chain,high⟩ := Bool.and_eq_true_iff.mp pass
      have lo := of_decide_eq_true high
      have hi := checked_chain_bound run chain
      have le : 2^u ≤ 2^s.inv := Nat.pow_le_pow_right (by decide) ufit
      omega
def edges (book : Codebook) (next : Nat → Option State) (width : Nat) : List State → Nat → Bool
  | [], _ => true
  | t :: ts, s =>
    let code := s % 2048
    let tail := s >>> 11
    if code < 1024 then
      decide (next code = some t) && edges book next width ts tail
    else packedHint t (book.symbols[code-1024]?.getD 0) && edges book next width ts tail
theorem edges_sound {book next width ts s} (later : ∀ i t, next i = some t → ¬Possible full target t)
    (ok : edges book next width ts s = true) : ∀ t ∈ ts, ¬Possible full target t := by
  induction ts generalizing s with
  | nil => simp
  | cons t ts ih =>
    simp only [edges] at ok
    split at ok
    · obtain ⟨found,rest⟩ := Bool.and_eq_true_iff.mp ok
      intro z hz
      rcases List.mem_cons.mp hz with rfl|tail
      · exact later _ _ (of_decide_eq_true found)
      · exact ih rest _ tail
    · obtain ⟨cut,rest⟩ := Bool.and_eq_true_iff.mp ok
      intro z hz
      rcases List.mem_cons.mp hz with rfl|tail
      · exact packedHint_sound cut
      · exact ih rest _ tail
def rowOK (book : Codebook) (next : Nat → Option State) (width : Nat) (s : State) (data : Nat) :=
  !doneAt target s && edges book next width (Fused.children s) data
theorem rowOK_sound {book next width s data} (past : ∀ i t, next i = some t → ¬Possible full target t) (ok : rowOK book next width s data = true) : ¬Possible full target s := by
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
  let xs := wordsFor roots ((code/8) % 64) ++ extras dict 5 (code/512)
  ⟨xs.foldr insertWord [],total-u,u⟩
def SafeN (bank : Nat → Option State) (first len : Nat) :=
  ∀ i, first ≤ i → i < first+len → ∀ t, bank i = some t → ¬Possible full target t
theorem appendSafe {bank start a b} (x : SafeN bank start a) (y : SafeN bank (start+a) b) : SafeN bank start (a+b) := by
  intro i lo hi
  by_cases cut : i < start+a
  · exact x i lo cut
  · exact y i (by omega) (by omega)
theorem noNext (i : Nat) (t : State) (h : (none : Option State) = some t) : ¬Possible full target t := by contradiction
end SixInputCompact
namespace SixInputCompact
open SixInputPrefix
def fieldsAt (pages : Array Nat) (width i : Nat) :=
  let word := pages[i / 16]?.getD 0
  (word >>> (width * (i % 16))) % (2^width)
def pageBank (dict : Array Nat) (total n width : Nat) (pages : Array Nat) (i : Nat) : Option State :=
  if i < n then some (decodeState dict total (fieldsAt pages width i)) else none
def chunk (book : Codebook) (bank next : Nat → Option State) (width : Nat) : Nat → Nat → Nat → Bool
  | _, 0, _ => true
  | start, len+1, code =>
    match bank start with
    | none => false
    | some s =>
      let n := code % 2048
      let bits := code / 2048
      rowOK book next width s (bits % (2^n)) && chunk book bank next width (start+1) len (bits >>> n)
theorem chunkSafe {book bank next width len start code}
    (later : ∀ i t, next i = some t → ¬Possible full target t)
    (pass : chunk book bank next width start len code = true) : SafeN bank start len := by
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
namespace MorningSuffix
open SixInputPrefix PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
end MorningSuffix
end PEqualNP.Outside.V_meta_133832__k13
namespace PEqualNP.Outside.V_meta_133832__k13
open SixInputPrefix SixInputCompact
namespace OneRow
open SixInputPrefix SixInputCompact
def Rows (book : Codebook) (bank next : Nat → Option State) (width : Nat) : Nat → List Nat → Prop
  | _, [] => True
  | i, v::vs => chunk book bank next width i 1 v = true ∧ Rows book bank next width (i+1) vs

theorem joinRows {book bank next width} (later : ∀ i t, next i = some t → ¬Possible full target t)
    (i : Nat) (vs : List Nat) (h : Rows book bank next width i vs) : SafeN bank i vs.length := by
  induction vs generalizing i with
  | nil =>
    intro j lo hi
    simp at hi
    omega
  | cons v vs ih =>
    obtain ⟨hv, rest⟩ := h
    simpa only [List.length_cons, Nat.one_add] using
      (appendSafe (chunkSafe later hv) (ih (i+1) rest))
end OneRow
namespace Tables
namespace B5
def book : Codebook := ⟨[], #[0x7,0xb]⟩
def dict : Array Nat := #[]
def bank0 := pageBank dict 12 1 9 #[0x1ff]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_0 : SafeN bank0 0 1 := OneRow.joinRows (book := book) (width := 11) noNext 0 [0x10020040080300600042] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
theorem safe0 : ∀ i t, bank0 i = some t → ¬Possible full target t := pageAfter c0_0
theorem exclude : ¬Possible full target (MorningSuffix.rootState 5 7) := safe0 0 _ (by decide +kernel)
end B5
namespace B6
def book : Codebook := ⟨[], #[0x27,0x43,0x2b,0xb,0xf,0x7]⟩
def dict : Array Nat := #[]
def bank0 := pageBank dict 12 1 9 #[0x1fe]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_0 : SafeN bank0 0 1 := OneRow.joinRows (book := book) (width := 11) noNext 0 [0x80b01602c0380900e0240380900e01403805006000a5] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
theorem safe0 : ∀ i t, bank0 i = some t → ¬Possible full target t := pageAfter c0_0
theorem exclude : ¬Possible full target (MorningSuffix.rootState 6 6) := safe0 0 _ (by decide +kernel)
end B6
namespace B7
def book : Codebook := ⟨[], #[0x67,0xc3,0x6b,0x4b,0x4f,0x8b,0x43,0xb,0x7,0x27]⟩
def dict : Array Nat := #[]
def bank0 := pageBank dict 12 1 9 #[0x1fd]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_0 : SafeN bank0 0 1 := OneRow.joinRows (book := book) (width := 11) noNext 0 [0x2044088110220440981102204406813022044088110220440880d02604408811022044068110220440780d01a0340380900e0240580900e01403805006001ef] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
theorem safe0 : ∀ i t, bank0 i = some t → ¬Possible full target t := pageAfter c0_0
theorem exclude : ¬Possible full target (MorningSuffix.rootState 7 5) := safe0 0 _ (by decide +kernel)
end B7
namespace B8
def book : Codebook := ⟨[], #[0xe7,0x1c3,0xeb,0xcb,0xcf,0x18b,0x14b,0xc3,0x4b,0x47,0x107,0x87,0x27,0xa7,0x143,0x67]⟩
def dict : Array Nat := #[]
def bank0 := pageBank dict 12 1 9 #[0x1fc]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_0 : SafeN bank0 0 1 := OneRow.joinRows (book := book) (width := 11) noNext 0 [0x20640c81702604c0f8190260640781f03205c0a81303204c0c81d0360640981702e05c0781502604c0880f01e03c0380901a0240580900e01403805006001ef] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
theorem safe0 : ∀ i t, bank0 i = some t → ¬Possible full target t := pageAfter c0_0
theorem exclude : ¬Possible full target (MorningSuffix.rootState 8 4) := safe0 0 _ (by decide +kernel)
end B8
namespace B9
def book : Codebook := ⟨[], #[0x1cb,0x1c3,0xcb,0xc7,0x187,0x127,0x147,0x67,0x3df3840,0x3860828,0x3aeeb2c,0x2a28040,0x38c3144,0x1a3,0x383,0x38c2090,0x183,0x143,0x303,0x243,0x283,0xc3,0x1d3,0x3140028,0xc38698,0x3df38c0,0xd3,0x18b,0x193,0x12b,0x153,0x14b,0x6b,0x2298638,0x31c2090,0xab,0x3df3860,0x197,0x23cf140,0x31c3860,0x638cb0,0x9b,0x97,0x8f,0x10f,0x4f,0x313,0x213,0x10b,0x113,0x20b,0x8b,0x199,0x4920c0,0x23cf1c0,0x11b,0x293,0x93,0x4b,0x103,0x7,0x107,0x87,0x47,0x203,0x27,0x189,0x83,0xe3,0x43,0xb,0x10d,0x191,0x3aeea28,0x2a28044,0x2a28840,0xa7,0x3aeeb28,0x38c3140,0xa3,0x20c3144,0x35f3860,0x207,0x403,0x321,0x2b2c144,0x23cf144,0x3144128,0x13,0x2b,0x185,0x53,0x3140828,0x223,0x117,0x239c738,0x2298228,0x123,0x33,0x1b,0x17,0xf,0x1a1,0x228860,0x23,0x131,0x3aef964,0x738cb0,0x1f,0x135,0x2b2c040,0x2a28860,0x119,0x221,0x22cf140,0x22cf1c0,0x125,0x115,0x1471c0,0x3964828,0xcb28c0,0x2bcf1c0,0x3db0828,0x231,0x828298,0x2288b0,0x920c0,0x3960828,0x2b28040,0x3d60828,0x1d,0xc9,0x63,0x1b1,0x57,0x38eea28,0x3840828,0x111,0x99,0xc5,0x39f3840,0x39f38c0,0x35f3840,0x3144828,0x35f38c0,0x209,0x3acf144,0x145,0x65,0x121,0xd1,0x3aec32c,0x39f3860,0x35,0x45,0x8d,0x471c0,0x95,0x3144040,0x35920c0,0x8638c0,0x241,0x228840,0x9471c0,0x69a2cc,0x3aca2cc,0x22cf144,0x3aef960,0xb1,0x25,0x109,0xa5,0x2228040,0x2d,0x3160828,0xa9,0x3544828,0x3acf140,0x38ef960,0x2828040]⟩
def dict : Array Nat := #[0xffff,0xff00ff00,0xffff0000,0xffffffff,0xff000000ff,0xffff00000000,0xffff0000ffff,0xffffffffffff,0x55005500550055,0x550055ffffffff,0x5500ff005500ff,0xff000000ff0000,0xff0000ffff0000,0xff0000ffffffff,0xff00ff00ff00ff,0xff00ffffffffff,0x5050f0f00000000,0x5050f0f05050f0f,0x5050f0f5555ffff,0x5050f0fffffffff,0xf000f0f0f000f0f,0xf0f0f0f00000000,0xf0f0f0f0f0f0f0f,0xf0f0f0fffffffff,0x3333333333333333,0x55000000ff00ff00,0x5500550055005500,0x5500ff0000000000,0x5500ff005500ff00,0x5500ffff00000000,0x5500ffff5500ffff,0x5555000000000000,0x5555000055550000,0x55550000ffff0000,0x55550000ffffffff,0x5555555500000000,0x5555555555555555,0x55555555ffffffff,0x5555ffff00000000,0x5555ffff0000ffff,0x5555ffff005500ff,0x5555ffff5555ffff,0x5555ffffffffffff,0x55ffffff00ff00ff,0x88880000cccccccc,0x8888cccc8888cccc,0xaa000000ff00ff00,0xaaaa000000000000,0xaaaa0000aaaa0000,0xaaaa0000ffaaff00,0xaaaa0000ffff0000,0xaaaa0000ffffffff,0xaaaaaaaa00000000,0xaaaaaaaaffffffff,0xaaaaffff00000000,0xaaaaffff0000ffff,0xaaaaffffaaaaffff,0xaaaaffffffffffff,0xaaff0000aaff0000,0xaaff0000ffff0000,0xaaff0000ffffffff,0xaaff00ffaaff00ff,0xaaff00ffffffffff,0xaaffaaffaaffaaff,0xcccccccc0000cccc,0xddddccccddddcccc,0xddddffffcccccccc,0xf0f0f0f000000000,0xf0f0f0f0ffffffff,0xf0fff0f0f0fff0f0,0xfafaf0f000000000,0xfafaf0f0aaaa0000,0xfafaf0f0fafaf0f0,0xfafaf0f0ffffffff,0xff00ff0000000000,0xff00ffff00000000,0xff00ffff0000ffff,0xff00ffffff00ffff,0xffaaff00ffaaff00,0xffaaffaa00000000,0xffaaffaaffaaffaa,0xffaaffffff00ff00,0xffff000000000000,0xffff0000ffffffff,0xffffff00ffffff00,0xffffffff0000ffff,0xffffffff00ff00ff,0xffffffffffff0000]
def bank0 := pageBank dict 12 1 9 #[0x1fb]
def bank1 := pageBank dict 11 19 16 #[0x89db6bf3abfb63fb63f3a3fb09fa08fa0ffa0f7a1ffa1fba2fda33ea4bfa4bf2,0xa7fbb1fb97fb]
def bank2 := pageBank dict 10 127 25 #[0x4a047ca503fe5283ff2941fb9a625f95812fca5897e5104bd20024f95512fc92887e40043f24a1bf925027c52811e2004bf9,0xa619f5580cfaa5867d51033ca6a19f1550cfa98867d4c433e2a219f55812fea2097b4c44bf20021fd5112fc8006ff49409f9,0xae0fdd3107ee9883f643c19ba800fdd0f026e6985fb5602fda9617ed350bf48005bb5542fda6217ed310bf4a885fb45c0fd9,0xa60ffd4b07ee9a83fe400affaaa0fdd3107fe9883fe40019faa20fdd00207e87813f23c08f9a60fdd5807eea203f34d41fb2,0x56fd5503de9881ef4c40f72004efd001cfe800e7e52c0f7a8807ad3503dc8381af5580f7aa207bd4e03de9c81ef4e40f72,0x36f955023e98811f4c408f208037d54023ea8811f41004fa8a046d36023ca981ef5600f7a9607fd4403f69a81fe4000dfa,0x2af900287ec0027f54c08fab0047d4b023ea2011b4d408f2aa04fd31027e98813e40007fa0054fd51027e8000bf4008bda,0x47e80007f40021fa0018ed00137caa92f76000bfa8831ed80157ea58c7e71063d30030f9cf18ece48c7a6c455f2]
def bank3 := pageBank dict 9 245 34 #[0x4512f4400004df1aa25023c5288408f10021023c5281006f1a825023c5286c08f14a04013c6289408d10026023c401604bf9004412f6400c44bf1000010fe4000037f9,0xaa4b12ec800e44bf1004410f48000041f2004210f8800e443f1004012fc6989408f1b025023c6589408f1882502344009008f1aa25027c5288409f10021027c5286c09f1,0xa225023c4006c08f98a250236620940fd90025037e4006c0ff90000157e588941ff1001b07ee6c0941fb9882507e6588941fb1002107ee600941fb10025047c4009421f1,0x2500fe620c44bd2003110dc801404bf200310dfcac09408f9882502365889409f10021027e401504bf9a225027c4006c09f9004512f65889408f10021023e6a09408f9,0x961703f65a85c0fd1001603f64005c0dd9004e0bf6400e42fd900390bf44006421e9aa4b0ceaa20c433ca96310cf8a20c433c200300cf8a78c433a292310cf08014033ea,0x1e0c026e4003c07b9004507e66003c09b9003607ec400401fb9001704766a92c2f9a001702f6400c42dda96310bf4800c02fd200310b74a78c42f9200500bf68005c13d9,0x883107e4800c01fb2ae3107eca48c41f927c3107ec800f863b2622a07ec4015c19ba004607e6800ec1fba803107ecac03c08b9880f02266b83c08b9620f026e5883c09b1,0x87e6a83c08b9620f023e5883c08f1000c023e6a03c08f91e04012e6283c08d90040023e5b03c08f10010023e4003c11b9002607ec4003c05b9883107e6800a81fb9,0x622a07fc400008dda005007ee8000077fa004018fca983c08f9960f022e5a83c08f1aa0f026e5883c09f9620f027c4003009f9a20f026e401141fd90040027e400d81ff1,0x4103da801400f7a004c03de800dc0f7a883903d49c8dc0f72003703dc9c8b80f62000f047e400981ff1002a07fe658c41fb2003007fc8015c63f2923107f4800f863f2,0xaa4b03cea20c40f5a963103dca20c40f52003003dca78c40f32923103d48000099fa00001bfe8011073d200391bfc800006ff2003918dc800e45de2004d03de800e00f72,0x923102349a0c408f20034023c988a808f1002a023c4002408f96204013ca28c408da8a310234800cc08f2000026fe800400ff9001803f64000071f2002603fc4000083ea,0x30023ca78c409b292310274800d063f200001a7c988a809f1002a027c4014008fa0009027e400c405f2004518f68011463d2000019fc800d008fa002a023e678c408b2,0x4915748012c55f200441574800a84ff2000013fc800a84372002a0efc800a83bb20031157c4000015faaa4b022ea20c408da00001a7e800a809f99631023ca20c408d2,0x310c768011055da000013fe800c421f2004818f4c00c431d2000015fca79106393003105ec8011c63d300310974a20c455d2003113fc8013c55b200310efc800c43bb2,0x75f2000006fe8000045f20055086e8012c0bba]
def bank4 := pageBank dict 8 247 43 #[0x4410811a2000020023c401084204f0800008c43f100000008fe200004510f440094460478802108408e1002310811e2000023023c6a094360478802288408d1000011011e200883112f4400006221b880000c437f1,0xd81bf20000000ffe40000882aec80000004ff900310d83f6310622507e4400c4420f98801d8941fb10000000afe200aa25086c400006e25f880000dc43f10000210e7c200003b12fc6a92c4a0458800009447f1,0xc82bd2000025057c620c44a046880000d04bf1003110812e200000011fe401404a0478801886c09f100002a06ff2008a3112f4400d04a047880188840871000011811f200621b023c4015036047cc51889408d1,0x1d05fa2009e310b64800002e0aec80001342fd900001c05fa200004c0bf6400000015ec80000dc2fd900391b85fa20000370bf4400007216e8801c8b82fc100310c843c20090310cf0a79106219c100238c433c2,0xae31078116324620f02645f0c41e04d8801f0c409b100341883f6200003407ec4015c18045c802303c099900000783b72008a3107e640114620fc8801d83c09b98031078136200003307ec400c4200fd8800003c1bb9,0x471883f2400621d07ec401107c31c9001f0c43bb10000188776310622a07e4400c44e0fd880248a81f91003e1503f6200003e156c400001802dc800007c1fb900401503f6310620f022640000680fdcc41883c0891,0x620f0200962001804012e628c41e046880000ec08f9004018811e200a840023e400cc1e0478802a84008b9003108011e200000d023e40000740fd880220a81f9900001383f7200903107e480000560fd8801883c05b1,0x3bf200a00f022e40114620fe880000ec09f9004018813e200003307fc40000aa10dc80000c421f1000000037f200680f023e648c41e0468801f0c408f1683107811e200680f023c400008c046c800003808f9,0x18877e200622707fc40124540fe880000f855f100000782b72000040157c40000680ffc801503c09f89631078116200600f023c648c41e04e8801f0c409f100341883fe200003407fc588a81e04f8000011809d9,0x1b88fe20000371778800001a07bc80000880f7100000501ef200000e03de400004607bc801c88c0f7100521b81e64006e2303dc400004607b8801b8b80f6200001383ff200002b07fc4011c620fe900188481fd1,0x19011e4005404013c4011454046ccf228c40892004a18811a514622a02344011454046880000a008f100550801e7200621003dc401206207a94f220c40f1200471881ea40000390c74400007223f880001486fb2,0x3116811c4006227023c400d05e047900250d008d2003416811c4006827023c400004e047880278a808b100310e811e200621d022c40124540468801a0a808f1002a0e811e200541d022c40000560478800002808f9,0x1a0abe200962a023c40110540468801509c08f1002a0e813e200541d026c40000000afc800000065f20000228abb2009e4518e4800009431e900228c455d10000228aba2000027023e4013c68045900248d008d2,0x9e44188112400620b026c4011c620469000013c69b20000248d3a400003116f8800006227f880000d05ff20000250d3a400003416f8800006827f8c4188a808d1004f150136200621d027c400c43a04d880248a809d1,0x4f220ab2400004f13ec80110621dc9000011c55d200002489fa400002a087c400004e1cf9000010c4fe2000013877e400882a0ee4800004e1dd9001f0a83bb10044188aba200004915744011054046c80240c408d2,0x1002ee400006213e900278c4319200441882f240000310a74800006211e9000012055d2]
def bank5 := pageBank dict 7 117 43 #[0x4a1883f22008a3e18e4400007a0fdc80200d01fb100521b85f220000370b34400dc5c17e080000d037f100340d811e20000000f7e400008437f0800010847e100001186b6200842302384008c340458800011446d1,0x471503f2200922707e4400f84e0fd880220f8559100001f09f6200001e07ee401004e0fd8c81883c08918e310781123107c31022440124680fc8801f0d01fb100001f0d36200943407e4400d05a0fd0801f8d01fb1,0x923407811a2007c34023c5889c1e0478341783c08b1943407811a2d05a0f0238400fc680478b41383c08f00032078116200003d023e40100680478801884c1f9100001903f6200621407e440110621dc880240a81f91,0x491383fa200003e13fc400008027f8c71883c08d100491a03fa200003e1a7c400d05e0fd880250d01fd100341683fc200003f1a7c648a81e04e8001f0a809f00000000f7f20000401a7c401005404f8001383c08f8,0x340e811e200681d022c400b454047080000a408f19e45150112314621d022440128540468c515074089100002908f620000370d6c400005c23f0802908c0f3100230d01e62005c2303d8400c4280fe880238a81fd1,0x7c2a0e81360008a3105e44013c8a2ac880228c43b910000250aba2008a2a0ee44013c4e0458802489c08d1003416011e2005e27023c400d0380478802509c08d1002d13811c200863402384009c380478802189c08e1,0x8831058112200003405ec400009227e880000d059f100001a073e200004a13f4400008634f080240a808d19e44150112310621d02244011c54046880000d03bf100001a07762004e1d023c620a83a0448801387408b1,0x18860179100001f89fe2007c270eec40000902ae8800011c55d1]
def bank6 := pageBank dict 6 15 43 #[0x3c13dc400009443e0be1387408b0004a218118200003c1a5c638a81e0468491383c08d0003e13811e0007834021c5789c1e04584a1383c08d05a2707811c0007e27023c001004e0478001e0d01f31]
def bank7 := pageBank dict 5 1 33 #[0x1e09c0870]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c7_0 : SafeN bank7 0 1 := OneRow.joinRows (book := book) (width := 11) noNext 0 [0x0] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
theorem safe7 : ∀ i t, bank7 i = some t → ¬Possible full target t := pageAfter c7_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6_0 : SafeN bank6 0 12 := OneRow.joinRows (book := book) (width := 11) safe7 0 [0x0,0x0,0xb,0x0,0x0,0x0,0xb,0x0,0x0,0x0,0x0,0x8790f21e021] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6_12 : SafeN bank6 12 3 := OneRow.joinRows (book := book) (width := 11) safe7 12 [0x0,0x22c4468791622c037,0x111400016] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
theorem safe6 : ∀ i t, bank6 i = some t → ¬Possible full target t := pageAfter (appendSafe c6_0 c6_12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5_0 : SafeN bank5 0 12 := OneRow.joinRows (book := book) (width := 11) safe6 0 [0x21e43c8790f21e43c88b0f21e43c8790f22343a8790f21e44687911a228e7,0x87911a1e4468750f22c04d,0x21e4468b10f22346588d0f21e4458830f22308f,0x43c8790f21e43c8b10f21e058,0x10f21e4688790f2344468d111a22c3c8831a23409a,0x8790f23443c8791a2234688d11a234079,0x43c87911a1e02c,0x22300b,0x0,0x22c4588b11a23445b8d11a234063,0x22344688d11a22c468b111a234468b111a1d45888d16222c5888d162230e7,0x44688d11a2c43a88d11a23058] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5_12 : SafeN bank5 12 12 := OneRow.joinRows (book := book) (width := 11) safe6 12 [0x111a1e016,0x11622c4458790f21e042,0x22344688d11a1e037,0x10f21e43c8790f223042,0x88c0021e021,0x43c8790f21e43c8790f21e058,0x8790f21e4658790f21e43c8790f21e079,0x87911a1e43c88d11a234468b10f221879,0x111a23016,0x43c8790f232c3c8790f21e43c8790f21e084,0x8b11162c44687911a2c04d,0x44688d11a22c3c87911a2c43c88d19622884] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5_24 : SafeN bank5 24 12 := OneRow.joinRows (book := book) (width := 11) safe6 24 [0x111a22c3c88d16223042,0x111a21816,0x88d0f21e021,0x10f22343c87911a2c43c88d0fe2306e,0x22344688d11a3445887911a1e063,0x88d10e23021,0x8790f21e4658790f21e43c8790f21f879,0x43c8791963443c8790f21e43c8d10f21e084,0x10f21e43c8790f21e43c8d10f21e06e,0x8790f21e4688790f21e04d,0x8790f21e43c88d0f21e43c8791621e079,0x22343c88d0f22344387910e1e063] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5_36 : SafeN bank5 36 12 := OneRow.joinRows (book := book) (width := 11) safe6 36 [0x43c8790f21e43c8791621e058,0x10f000816,0x43c8790f21e02c,0x21e43c8790f21e43c87911a1e063,0x500800c0102c,0xd11401021,0x180b,0x200b,0x111802816,0x2003816,0x8790f003821,0x400b] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5_48 : SafeN bank5 48 12 := OneRow.joinRows (book := book) (width := 11) safe6 48 [0x80b,0x12a400816,0x10f21e016,0x22344688b1a21e037,0x12a403816,0x2404016,0x87802a34021,0x0,0x22300b,0x21e00b,0x8790f21e021,0x22300b] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5_60 : SafeN bank5 60 12 := OneRow.joinRows (book := book) (width := 11) safe6 60 [0x44588d1a00482c,0x87910c00821,0x87910c03821,0x88d10c04021,0x46888d1600482c,0x111a1e016,0x10f21e43c8790f21e43c8790f22286e,0x43c8790f21e43c8790f223058,0x8790f21e43c8790f21e43c8790f223079,0x10f21e4688790f2344468d10f23406e,0x43c8790f22c43c8790f21e058,0x8790f21e43c87911a1e43c8790f21e079] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5_72 : SafeN bank5 72 12 := OneRow.joinRows (book := book) (width := 11) safe6 72 [0x21e43c8790f223037,0x43c8790f21e43c8790f222858,0x21e43c8790f223037,0x8790f21e43c8790f22304d,0x21e43c8790f21e43c8790f21e063,0x21e43c8790f21e43c8791621e063,0x21e44688d11a2343c8790f22c063,0x10f223016,0x87911a2c43c88b1161e4458790f21e079,0x22343c88d11801037,0x43c88d1621e44587911405c4588b1161e084,0x87911622c4588b11622c458790f001879] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5_84 : SafeN bank5 84 12 := OneRow.joinRows (book := book) (width := 11) safe6 84 [0x43c88b1163445887911405c4588b11402084,0x88d11a23021,0x88b0f002821,0x22c00b,0x21e4468d11622344587911620c3c8790f00408f,0x87911a2343c88d116234458790f21e079,0x8790f21e43c87911a1e04d,0x11a22c4688d111a1e4688b111a3406e,0x8790f21e43c8790f21e04d,0x21e43c8790f22343c8790f234063,0x8790f21e43c87911a2304d,0x126806016] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5_96 : SafeN bank5 96 12 := OneRow.joinRows (book := book) (width := 11) safe6 96 [0x21e4468b111a1e4468cb0f21e43c8791600608f,0x111a234468b11161e43c88d11a4d06e,0x43c8791180382c,0x8790f21e43c8790f21e43c8790f21e079,0x21e00b,0x111622c5888b11a344688b11621e44588d1140489a,0x22344688b0f21e44688d11a23063,0x44688d1622344688d11a234458790f223084,0x88b11621c4588d1a22c43c88b11654879,0x10f23443c8d111a344468871a23446801b1a23409a,0x4688d1116324688d11a22c4468d11a006884,0x10f21e016] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5_108 : SafeN bank5 108 9 := OneRow.joinRows (book := book) (width := 11) safe6 108 [0x22300b,0x8791a21e4648791a22c4468d11a22d879,0x8790f21e43c87911a1e43c8790f21e079,0x111a234468790f2234588b111a2c06e,0x4588d11a2324688d111a3443c8b111a34084,0x11a2344688d11163443c8b111a3406e,0x111a1e44388d10c06042,0x21e00e8d110c01037,0x10f21e43c8b10f21e43c8b11621e06e] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
theorem safe5 : ∀ i t, bank5 i = some t → ¬Possible full target t := pageAfter (appendSafe (appendSafe (appendSafe (appendSafe c5_0 c5_12) (appendSafe c5_24 c5_36)) (appendSafe (appendSafe c5_48 c5_60) (appendSafe c5_72 c5_84))) (appendSafe c5_96 c5_108))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_0 : SafeN bank4 0 12 := OneRow.joinRows (book := book) (width := 11) safe5 0 [0x4439130ee1dc3c8770ee1e43b8790ee1f43b88d0ee1dc458790f21e0dc,0x88d11a2348a88d11a2344388d1622344688d11a2345888d0ce2c44688d11a21c46867162234588871622343388b10620981,0x4458791161e44588b1624543c88b1161e4459092261e43c88b1164244688b11622c4588b0f21e134,0x43c8790f21e43c87911a234658790f21e43c8790f22c43c8790f21e43c8b111a1d43c8790fe2343c88d10e1d160,0x10f21e43c8790f21e45888d0f21e43c8790f21e4468790f21e43c8790f21e43e88d11a234438670e80014a,0x21e43c8790f21e037,0x88d11a2344688d11a21c3f88d1621d44688d11a234468760062345886711a234468b110e2c44687f0e80044388716223181,0x21e4468b10f2234658790ee234588b10f22c44388d10e19c3c87910e21c430051622c113,0x8790f21e43c8790f2234458790f21e4648790f21f43c88d0f21e43c8790f21fc438790fa2343c88d10c01155,0x44388d0f22344687711a1e4468cb0f2234588871621e43c8870fa21c438790f21e4438cb0f221c3f88d16221960,0x43c8790f21e43c8830fe1e43c88b1061e4418790f21e43c8790f21e43c8790f221c3c8790f22344588b1160a960,0x21e4418790f21f43c8791061e4418790f222c418750f21e43c8790f21e4458830f21e43c8790f2218038790f21e44688b11622997] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_12 : SafeN bank4 12 12 := OneRow.joinRows (book := book) (width := 11) safe5 12 [0x44688d116234458b11162c43a8791161e4438790fa1e44387911a22c4688b11622c4588b11402134,0x8791161e43c88b10e4ec3c8790f222c3c87f11622c688b110e21c4388b11622c4582b11622c4588b11402155,0x8790f21e43c8790f2234468790f21e43c8790f22343c8790f21e43c8b10f21f43c8790fe2343c8870ea1d155,0x44688d11a2344688d1622344688d0ea2344687711a2c44688d11a2c44388d0fe1f4438872762c4468b110e1d160,0x10f21e4458791161e43f879116234458791161e44387910e1e43f87911a22c4688b11622c4588b11622c4188b11620976,0x21e43c87d0f22c43c8790f21e43c8790f22308f,0x88d10e44c3b8790ee2343b8770ee2c4338771161e43b8790f221c3b82b1161e43b88d11a1e129,0x23446888711622c838d11163444500b1a221c4588b1a222c6888b13e1f44588710e19c6888705621c4588b11622c4f88b13e27997,0x44688d116234458b10ea1e4458791161e44587d10e1e43c88b11a22c4588b11622c4500b0f21e134,0x111a2344588d1162c43a8791161e4458791161e44587d10e1e43c88b11a22c4588b11622c4688d0f21e14a,0x44688d11a2343c88d11a1d44688d1620ac4688d0f2230b0,0x8790f21e43c8791061e43c87911620c3f8790f21e43c8790f222c4182b0f21e43c8790ee1f43c8790f22345988b11622981] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_24 : SafeN bank4 24 12 := OneRow.joinRows (book := book) (width := 11) safe5 24 [0x45892b0ee1e43b8870ee1dc688730ee2c43c8870ee0ac3c8790ee1dc588b10f22c43b8870ea2c134,0x8792a21e43c8790f21e43c8791a22c43c8790f21e43e8790f2234588790f21e43c87d1a21e43c8cb196234588671a234181,0x43c8790f21e43c8790f25443c8790f21e43f8790f222c3c8790f21e43c87911a2c4438751621e134,0x24ac3b8770f221c3b8790ee1dc3c8770ee1e43c87711a234468770f21e0e7,0x8791161e4458790fe1e4458791161e44587910e1e43c88b11a22c5988b11622c4588b11627c4688d0f21e155,0x222c3c88b0f222c458790f222c4688b1161e4438790fe1e43c88b11a22c5988b11622c4588b11a2313f,0x21e4439130ec0343c8790ee1dc3b87910e2343b87910e1dc3f87911a1dc598870ee22c3c88d0f21e13f,0x221c3b88711a1d837,0x10f21e4648790f21e43c87d0f21e43c8790f21f43c8790f21e43c8790f21e45888711a2191e,0x21e43c8790f21e037,0x43c8790f21e43c8791962343c8790f21e43c8790f21e43c00f11a1e0dc,0x88711a1e44688d10e2343c88d1961e44688d10e2c43c87910e1f4438870f21e4468b10f22345887910e1f955] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_36 : SafeN bank4 36 12 := OneRow.joinRows (book := book) (width := 11) safe5 36 [0x8790f21e43c8790f23243c87911a1e43c8790f21e4648790f23443c8c90f21e43c8791922343c87919632c4687711a34181,0x87911a21c468b10f21e00788d11a1e44387d16221c4387910e1f43c88710e2345888d11a1e4588b110e1d155,0x4458d11161e4458791162c4338791161e4459090ee1e43c88b1164244688b11622c4588b0f21e134,0x221c4387710e1e037,0x8792a61e43c87911a1dc3b01111a1d879,0x10f21e44688d0f21e4468791961e43c8790f22343c8790f21e44688d1621e44688d11a2311e,0x8790f222c3c88b0f21e44588d1161e4458791161e4438790fe1e43c88b11a22c4588b11622c4688d0f21e155,0x21e43c8b11624cc3c8790f21e4588791622c45888d1622c4468b10ce2c45888d11a234588871622c13f,0x44688b11a22c5888b0f2234458791161e4438780221e43c88b1164244688b11622c8488b11622c4688d0f21e160,0x110e21c6893311a21c4388d10e0aca988d11a21c4382b16221c6887910e21c4388711a234588871622194a,0x44688d0f22344693b11a1e46588d11a2344688d0f22344688d1621e44687911a1e44688b11a20934,0x11622c43c8b11624dc58879162234588b1162234588b1162344468b111a2c4438b11622c11e] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_48 : SafeN bank4 48 12 := OneRow.joinRows (book := book) (width := 11) safe5 48 [0x22c46888d1a2344688d11a23444591b1164640982f11604c45813116460e7,0x111a2344688d11a344589211624745891f16247c4581311a470c6,0x11a2344688d11a23444591b116464aa82f11604c45813116460c6,0x11621e4588b11621e4588b11a21cc468b11622c468877162234588771622c0f2,0x8d11a221c4588a026344458d11160ac6888711622c4f873116344458d110e21c4388710e3444588b11622955,0x22344688d11a2344688b1661980a88d11a2344688d1162cc338b111a2344688711a2c44688b05622c5888d1162316b,0x88d1662344686711a234468b11662d80a88d11a2344688d1162cc468b111a2344688b11805c5888d11622c5888d11623181,0x88d11a2344688b16219c4588d1162344388d116234458671162280988b11622c4588d11623129,0x4588b11162345888b1a21cc4588d1162344588d11619c4588d11622c4588b11622c5988b1162cc4588d11623160,0x44688d11a2343a88d11a21c1588d1620ac4688d11a19c4688d0ee19c468b111a2343388d10e2345888d10e21c5888d10e2198c,0x22344688d11a2344386711a2344688d11a2344688d1662344688b11a2345882b11a23113,0x88d1662344688d11a234458b311a2c45988d11a2344688d1162cc158b111a2344688711a2c44688b13e22c5888d11623181] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_60 : SafeN bank4 60 12 := OneRow.joinRows (book := book) (width := 11) safe5 60 [0x111a2344688d11a2344688d11a2344688d0ce234468b311a2344688b11a2345882b11a2311e,0x22c4588791621e4588b1162234588b1162234588b1162344468b111a2c4438b11622c113,0x88d11a3445884516205c588c116247c4592511a480a5,0x111a2344688d11a234458b30ea2c45988d11a2344688d1162cc338b111a2344688711a2c44688b13e22c5888d11623176,0x4588b1162234588791622c43988d0f2234468b10562c44687911a21c588b116232908,0x4588b11621e43c88d1623443987911a1dc4688d11a1e45888d0ee1d8dc,0x8791961e43c8cb0f21e43c8791961e45888d0f21e4658790f22c43988d0f21e43c8790fa234468790f22c43c88d0ee19981,0x126a1e43c8790f21dc468760321d86e,0x8d126a1e4468790f23444387711a2c44601b0ee1d8a5,0x43c8790f232c658790f21e4658791622343c8790f21e45888d0f21e43c87803e2c4468790f22c43c88d0ec07160,0x43c8790f21e43c8790f21e43c8790f21e43c87f0f21e43c87911a1dc468b110e1d108,0x8791621e4588790fa1e4468b111a2c4468b10f2234468b10562c44687911a21c588b11962c129] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_72 : SafeN bank4 72 12 := OneRow.joinRows (book := book) (width := 11) safe5 72 [0x8791622c4589570f21e43c8b10f21f43c87911a1e43f8b111a2c4468b111a2c4158b1162234588871620ac588b10ce2c181,0x10f21e43c8790f22343c8790f21fc3c8790f22c09a,0x21e4658790f232c3c8790f232c3c8cb1922c4468790f21e43c8791961e45888d0f21e43c87804a234468780461e45887916008197,0x8790f21e43c8790f21e4648790f21e43c8790f007c3c8790f00ac3c87909e1e43c8791621dc468b005009955,0x10f22c4588b005a1e43c8790f21e4588791922c45888d1622c4468b003a2345888d0ee1dc588b11600994a,0x49a8790f21e43c8790ee2c43b0290ee1d884,0x10f22344688c05e1e43c87911a1e46588d0f21e44687911a1e44601f11a2343c8b111a1e44602b0ee1d94a,0x10f21e43c8791961e43c8790f21e4658790f22343c8790f21e43c8b10f21e0f2,0x111a2346388d11a344588b111a2344688d1180c4588b10ea234658c711a2346888d1622345893405a2c4468c71a234176,0x8790f21e43c8791961e43c8790f21e43c8790f21e43c8790f21fc3c8790f21e43f8790f21e4658790f232c4601916221981,0x111a2344688d11a2344688d0ce21c3c87911a2344688d1624d45888d1623443b8731622311e,0x12561dc3c03310e1dc3c8871621dc3c8770ee1e43c8770ee2c4588771621f8f2] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_84 : SafeN bank4 84 12 := OneRow.joinRows (book := book) (width := 11) safe5 84 [0x44692b0ec0d43c8870ee1dc468871621dc468790ee324438770f21e43b88d11a234468771621e134,0x22c4588b111a1e45888d11a2c4158b116221c588b11620a8bb,0x44688d1180e44688d11a1dc438b006e2344688d11a2343b87716219c3388d11a2c43b8b10e62343b88d1622343e8770ce1f18c,0x4958771180ec3b8870ee234438b10ee1dc3c8770ee2c43b8770f21dc3b88d1622c43b8b10ce2c134,0x43c8790f00fc3c8790f21e01e8790ee21c3c8790f21e43c87d0fa1dc3b8790f21e4418c911a1dc3c8790fa1dc3c8770fa1e18c,0x8790f21e43c8791961e43c8790f21e43c03d0f21e4648790f21e43c8790f21f43c87911a2c01d0371621d955,0x21e43c8790f21e43c8792a21e43c8780821e43c8c90f222c3c8790f21e4468b12540e43c8b11461e13f,0x21e43c8780861e43c8790f21f43c87710e1e43c8790f21dc3b8790f21e43c87d11a1dc3c8790fa1dc3c8770fa1f16b,0x92b0ee21c3b87710e1dc3b8770ee1e43b8771621dc3b8790ee1dc468770ee1f0fd,0x2234468d111a1e45802d16233c5884f1620bc950431600e0bb,0x92b0ee1dc4687710e1dc468770ee1dc3c87711a1dc3b8770f21dc3c88d11a234588770f21e129,0x21e43c8d10f21e43c8d10f22344602f11a33c3c0450f20bc3c03f262460e7] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_96 : SafeN bank4 96 12 := OneRow.joinRows (book := book) (width := 11) safe5 96 [0x4588b11621e4468791622344687711a2343c8b11962c43c87711a1dc580471622c108,0x8790f21e4658790f21e43c8cb1962c4468790f21e43c8791961f45888d0f21e43c8c90f2234468790f22c43c8b10fa1e181,0x10f21e43c8d10f22344603111a33c3c0490f20bc3c041226460c6,0x8790f21e43c8791961e43c8790f21e43c8790f21e4648790f21e43c8790f21f44688d0f21e44603316221955,0x21e43c8790f21e43c8790f21e43c8790f21e43c8c90f222c3c8790f21e44688d11a4ac3c8b10fe1e13f,0x10f21e43c8cb0f21e43c87919632c5888d0f21e43c8790f232c3e8b111a1e43c8790f2234468790fa1e45887916221976,0x8790f21e43c8c90f21e4468790f22343c8790f21f43c8790f21e43c87911a2c0fd,0x43c8790f23243c8790f22344688d0f21e43c8790f21e43c8790f22c0dc,0x10f21e43e8790f21e43e8d10f21e43c8790f21e09a,0x21e43c8791921e43c8791921e43c8790f21e43c8790f22343c8790f21e43c8790f21e43c8b111a1e13f,0x21e43c8790f21e037,0x43c8790f21e43c8790f21e46588d0f21e43c8790f21e43c88d0f0128dc] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_108 : SafeN bank4 108 12 := OneRow.joinRows (book := book) (width := 11) safe5 108 [0x8790f21e43c87911a1e43c8790f21e4468790f21e43e8790f21e43c8790f232c3c88c09a1e129,0x10f21e43c8790f21e43c8790f21e4468790f21e43c8790f21e43c8b111a1e0f2,0x88d0f22344686711a2344688d11a2346887911a1f0a5,0x111a2343c88d11a2344687911a31c4687911a3444687911813c3c88d0f2230f2,0x8b11621e44688d162234688791a21e4588791621f4588790f21e43c87911a2c0fd,0x43c8791961e43c8790f21e46587911a2343c8790f232c3c8790f2234338790f21e43c8791621e43e8790f22343c88d0f21f18c,0x8b11621e45888d162234588b1118164588d116015c5888d1601545888d11a2c0298b116014129,0x43c87911a2c43c05f0f21e43c8b00b816884,0x10f21e43c8790f21e43c8790f21e43c8790f232c468790f21e43c8790f21e43c88d0f01711e,0x8790f21e43c8790f21e43c8790f22343c8790f21e43c8790f21e43c05f11a1e0fd,0x2234588790f21e43c8790f22c0258790f01808f,0x88d11a2344688d0f21e44688d11a19c4688d0f22344687911a0ac4687911a218fd] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_120 : SafeN bank4 120 12 := OneRow.joinRows (book := book) (width := 11) safe5 120 [0x111a1e44688d11a1e44688d16219c3c88d11a2345887711a1e44687911a1d8f2,0x44688d11a2343c88d11a1d44688d1620ac4688d0f2228b0,0x22344688d11a2344687911a2344686711a234588670f21e44688d0f21e44687711a1e44687911a1d93f,0x43c9530f21e43c88d0ee1dc468760c818884,0x11621e4a987911a1e45887710e1dc4688c0ce1d89a,0x44688d11a2344688d0f22344688d0f22344688d0f21e44687711a1e44687911a1d908,0x8790f22c44688d0f21e43c8791621e4658790f22343c88d0f22c4588b116221c5887511a23129,0x10f22343c88d0f22343c87d11a2344688d11a1e44688d1621e44687911a0ac4687911a2191e,0x87911a1e4468791962344693b0f21e43c88d0f21f43c88d11a2343c88d11a2c41587911a1e44682b11a1e44688711a0a981,0x49a05a0d41a02c,0x44688d11a2344688d1622343c88d11a234468790f2234468780e62303888d0f01bc468791181b134,0x45887711a1e4468760ee1dc468771181d084] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_132 : SafeN bank4 132 12 := OneRow.joinRows (book := book) (width := 11) safe5 132 [0x10f21e4a98790f21e4468770ee1dc468760e81a09a,0x21e43c0790f21e43c8770ee1d83b8770ec1a88f,0x43c8790f21e43c8790f21e43c8791a21e43c8790f22c43c8790f21e4588b111a2c108,0x10f21e43c8cb0f21e43c8790f21e43c8790f22343c8790f21e43c8b10f2230f2,0x9340c018821,0x22343c88d10e2344388711a2344606511a2188f,0x4439130ee1e03d8770ee1e44388d0ee22c588770f21e43b8771161e43b88d11818908,0x8b11622c4ab8b10f21e4468b111a2c4468b10f2234468b111a1e45888d10e2c4588b10fe2c129,0x10ee21c898770f01f43b8770ee1e44388d11a1dc3b88d1162c43b87911a1e43b8770ee1e43b88d1181a14a,0x43b8861001fc3b8870ee1dc438b10ee1dc3c8770ee1e43b8791a22c4458770ee1dc458771141a934,0x22343c88d0ee2303f8b10ee2303e88d0ec1688f,0x10ee21c898770ee1e43b8770ee1e43c8770ee1e43c8790ee1f43b88d0ee1dc3b8790f21e11e] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_144 : SafeN bank4 144 12 := OneRow.joinRows (book := book) (width := 11) safe5 144 [0x21dc438770ee1dc438770ee1dc3b8770f21e43b8770f21dc3b88b11a234458770ee22913,0x8d11601e46f0830242004d,0x111a2344688d11a2343c88d11a2345888d0f21e44688d0f21dc3c8b111a1e44687911a2291e,0x44687911a21c468b10ee2303d88d10c18084,0x43c8790f21e43c8790f21e4468e70f23943c8170f02143c811116040dc,0x21e4658790f21d43c8cb0f21e43c87d1922c43c8cb0f21e43c8790f021c3c88d0f21e43c8790f22c43c8790f22344688d10e1d197,0x8790f21e43c8791921e43c8790f02243c8791ca1e43c8790f21e43c8790f21e45887911a21929,0x8790f21e43c8790f21e4468e70f233c3c9590f24743c08911a470d1,0x21e43c8790f21e43c8790f21e43c8790f21e43e8790f21e43c8790f21e0428790f21e44688d11a2193f,0x8790f21e43c8790f21e43c8790f21e43c8791961e43c8790f21e43c8790f21e44688d0f21e44687911a21955,0x10f21e43c8790f21e4658790f21e43c88d11a1e4468790f21e43e8790f21e43c87911a1e11e,0x10f21e43c8792b61e43c8790f23443c87911a2343c88d0f21e43c87911a1e43c87911a2c11e] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_156 : SafeN bank4 156 12 := OneRow.joinRows (book := book) (width := 11) safe5 156 [0x8790f21e43a8790f21e43c87d0f22c43a8790f21e43c8790f21e4468790f21e43c8791622343c8790562c4468870561d181,0x43c8790f21e43c8790f22343c8790f22343c8790f21f43c8790f21e43c8790f21e108,0x44688d1a2234468d11a23444583311605c4384f11404c4508b116048dc,0x88b0ee22c4588b10e1d4458791161e44587911423c4387811a1e43c88b11a22c4588b11622929,0x8790f21e43c8790f21e44692111a564468a311805c4695d114238d1,0x8790f222c3c88b0f21e44588d1162344587910e1e4438790fa1e43c88b11a22c4588a11622c4588b11a23155,0x88d11a2344688d11a22c5988d1622cc3388d11a2344688b16657c5888d11a2344388d1623244688b20e22c5888d11623181,0x8d11162344588b11622c4588b0f21e4439411be33c4381710e46443817116460fd,0x44688d11a234458790f21e45894116233c588171624744381711a470dc,0x44588b11622c4588b11622c4394125633c4381710e46443817116460dc,0x45888d1622c45888d1622c4588d11a21dc5888d1622345887711a1e4588b10ea2c108,0x10f21e43c8790f21e43c8c90f21e43c87d0f22343c8790f21e0c6] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_168 : SafeN bank4 168 12 := OneRow.joinRows (book := book) (width := 11) safe5 168 [0x10f21e4658790f232c3c8790f21fc6488d11a32c3c8790f21e43c8cb0f22343c8790f21e43f8791621e43a8790f22343c8b10f21f9a2,0x43c8790f21e43c8790f21f4648b111a1e43c8790f21e04887911a1e43c8790f22dc3c8790f2234468b110e1d160,0x8790f23243c8790f025c3c87812a1e43c8790f024c3c87916e1e43c8790f21e45888716221929,0x43c8790f222c3c8fd0f23ec3c81f0f23e43c093116468b0,0x8790f22343c8fd0f23ec3c8450f23e43c09711a480a5,0x8790f21e43c8790f21e43c8790fa1e43c8790f21e45b8790f21e43c8790f21e45887916221929,0x111a2344688d0f22344687911a2344688d0f22343a88d0f22c44687911a328f2,0x21e43c8790f21e43c8790f22343c86b0f013c3c8450f20c43c09911a040e7,0x4588b10f21e4468b1162234688791a21e43c8791622c43c87911a1e45887916232908,0x43c8790f21e43c8790f21fc3e88d11a1e43c8790f21e4658791621e43c8790f21fc3c8b111a1d43c87911a1e160,0x21e43c8790f21e4658cb0f21e44688d0f21e43c8c90f21e43c8b10f02443c8791961e43c88d0f22c43c8cb11a1e16b,0x43c8790f21e43c8790f21e43c8790f21e4468790f21e43c8790f21e43c87911a1e108] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_180 : SafeN bank4 180 12 := OneRow.joinRows (book := book) (width := 11) safe5 180 [0x21e4468870ee2c43c87813e2304e88d11a1e44309316221c5b88710e1e44309b0f221c4388d1622c4588b110e1d16b,0x43c8790f21e43c8790f21fc6488d1161e43c8790f21e46587911a1e43c8790f220c648870f024c3c8790fe2343c8870f21f98c,0x21e43c8790f21e43c88d11a1e43c8790f232c3c8791621e04a8790f232c3c87911a1e43c8cb1962344609d11a1e16b,0x10f21e43c8790f21e43c8790f21e43c8cb11a1e43c8790f21e43c8790f21e43c09f11a1e11e,0x43c8790f21e43c8790f232c6488d11a1e43c8791961e43c8cb1962c43c8790f21e43f8791621e04b8790f22343c8b10f21f98c,0x22344688d11a234468870fe2345887511a2344688d11828c468b111a234468b116e21c5888d0ea21c430a11622343f8870fe1f997,0x88711a21c4688615a2305588d11a21c430a916221c5b88710e21c430a710e21c4388614a21c438870e814155,0x10f222c4588b11622c4386a0aa1444384510c29c438331160c8c6,0x10f222c4588b0f222c438fc0ae3ec4381f10e3e4430a9116468c6,0x44586a0b2114180ac15e0c858,0x21e44688d10e234430b30f21e44688710c2c45888716e1e44388710e1e43c8870fe1e44688d11a2c4438790f01696b,0x8790f21e43c8791162343c86b0f21443c8450f026c3c833116040d1] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_192 : SafeN bank4 192 12 := OneRow.joinRows (book := book) (width := 11) safe5 192 [0x21e44688b1162344588b0f21e44386a0be1444381f10e0c4430b1116468e7,0x21e44688d0f22344588d1161e45886b162144588451620c4430b311a480e7,0x221c4687911a2344388d0f21e44688716221c5b87910e21c438790f221c3f8790f22c43c88d11a2c4438790f01816b,0x8790f21e43c8791061fc3c87911620c3c8790f21e43c8790f222c418670f21e43c8790ec2d43c8790f22345988b11622981,0x222c6888b0f222c3c88b10e19c458791142ec3b8781721e43c88b1142dc4688b16622c4588b1162293f,0x11a22c4688d11a23444591b11646c3b01f11607c458ff1142d8c6,0x21e43c8790f23444692111a484460bd11a114469611142e8bb,0x222c6888b0f222c3c88b0f21e44588d1161e4438790fe1e43c88b11a22c5988b11622c4588b11a2313f,0x21e43c8790f21e43c87910e21c4683311a0444604711a114468ff0ee060e7,0x111a2343c88d11a4ec4687911a2344688d11a1e44688d11a2c43c88d0f22343c88d10e2311e,0x21e44688d11830c3c8790f2234460c10f21e43c88d11a2343c8b111a1e4460b511a2343c88d0f22343e8770ec2f96b,0x21e43c95218a1e43c8770ee1dc3b88d0ec1a08f] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_204 : SafeN bank4 204 12 := OneRow.joinRows (book := book) (width := 11) safe5 204 [0x221c3b87911a2306288c1822343c87916221c5b88716221c5b87910e21c438790f221c3f8791621e44387f0f21e16b,0x22344688d11a1d44688d10e1d4998b111a2344687511a234a90c311a2c44688d11a2c45b88711a1fc3a88710e2c4468b110e1d197,0x10f21e43c8791961e43c8790f22343c8790f21e43c8790f21e43c8790f2230f2,0x111a22c4688b16222c3c88d1161e4458870ee1e06487818e1e43c88b1142dc4688b16622c4588b03222c4588b11a23176,0x8791161e43c88b10c32c3c8790f222c430b10f222c5888b1a22343b8771a22c44588b1142dc4588b11622c4588b13c1a981,0x43c88d11a230668790f21e4468791962343c87911a1e44688d0f22305c88d11a1e44688d11a1e4460c70ee1d960,0x21e43c9530f21e43c88d0ee1dc3b0c911a1d88f,0x10f22344687911a230678790f21e4468861661e4468b111a1e44688d11a2343c88b11a1e4460bb11a1e44688b11a27976,0x4438870ee4cc4388711a218679531183344688d10e218688b110e2dc438d10f221c4388710e2c4438b110e4d160,0x111622c4588b10e1fc458791161e44e8781ae1e43c88b1143544688b16622c4588b13a22c4588b1143494a,0x4688d11a22c4688d11a2344458331160c8370231161144589d1163f8dc,0x8d11a222c648d11a222c688d11a23444591b1164683802511607c458ff114350fd] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_216 : SafeN bank4 216 12 := OneRow.joinRows (book := book) (width := 11) safe5 216 [0x4688330641cc228ff13836058,0x8791161e4458790fe1e4458791161e4459630ee1e43c88b11436c4688b16622c4588b11622c4589f0f21e155,0x8d11a21e4688d11a2344458331160443b84f11611445819116048d1,0x43c8d10f23243c8d111a344688d11a23444591b1164683b02b11607c458ff11436908,0x8790f21e43c87911a1e43c8791a23444692111a484460dd11a1144691f116588fd,0x44588b1163444588b1621e4458d1116324439400f00bc4381f10e46c430cb11646108,0x43c88d11a2306f8790f21e4468791962343c8b111a1e44688d0f22305e88d11a1e4588b111a1e4460dd1622c160,0x44688d11a234458790f22345894116037c58845162484430cf11a470dc,0x111622c4587911622c439412a40c44381f10e46c430d1116460c6,0x44388711a234438b110e21c4687711a19c4688d10e2c4438b710e3443c88710e21c438b11622c4438b110e4d160,0x4688d10ee21c450e11a222c6888a1b63443b877116344458d111627c3388b0ee1dc688770fa3444588b1163145988b1162798c,0x222c3c88b0f222c4588722a22c45879116494898780861e43c88b11438c4688b16622c4588b1162293f] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_228 : SafeN bank4 228 12 := OneRow.joinRows (book := book) (width := 11) safe5 228 [0x12561dc430e50ee21c3b87710e2c43b8770f21dc3b8b10ee1dc3c8770ee2343b8770cc2f91e,0x10f21e43c8790f22343c8790fe21c460c111a05c4689d11a04c3c0c61c80d8f2,0x8790f21e43c88d1a21e4460c311a05c4681911a04c3c0432540e0d1,0x221c3c0c502e3544e8121901f063,0x21e4688791a2234438d11a2344450a111659cb2965116274458ff114348e7,0x10f221c3c0a302e53c4e8121ac3986e,0x44687911a2344687911a2345888d16219c3c88d0ee234588b111a1e44687911a22908,0x8791a21e4648791a22c4468d11a22dc450b11160583f03d11606445813116468fd,0x4588d11a2324688d111a3443c8b111a344450cb1160584003f11607c4581311646108,0x8790f21e4688790f21e4460cd11a05c4684511a04c3c819256138d1,0x21e43c8790f21e43c8791a2344460b311a05c4692511a58c4691f116480e7,0x10f21e43c87911a1e43c8790f2344460cf11a05c4692511a49446813116470f2] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_240 : SafeN bank4 240 7 := OneRow.joinRows (book := book) (width := 11) safe5 240 [0x11a2344688d11163443c8b111a344450d111605c8904111606445813116460f2,0x11a2344688d10f21e44581f11605c3b8c111604c45819116468c6,0x8791a21e46888d1163443c8d10f21e44581f1160584104511604c4581f116460fd,0x43c88d0f21e43c87911a234460df11a33c3c0e90f247c3c92511a470dc,0x44688d11a2345888d0f23445884516205c580e916247c4592511a470dc,0x4688d11163443c8d10f21e44581f11605c9504911604c45819116460dc,0x11622c45888d11a2c45888d0f2234588b110e2c09a] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
theorem safe4 : ∀ i t, bank4 i = some t → ¬Possible full target t := pageAfter (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe c4_0 c4_12) (appendSafe c4_24 c4_36)) (appendSafe (appendSafe c4_48 c4_60) (appendSafe c4_72 c4_84))) (appendSafe (appendSafe (appendSafe c4_96 c4_108) (appendSafe c4_120 c4_132)) (appendSafe (appendSafe c4_144 c4_156) (appendSafe c4_168 c4_180)))) (appendSafe (appendSafe (appendSafe c4_192 c4_204) (appendSafe c4_216 c4_228)) c4_240))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_0 : SafeN bank3 0 12 := OneRow.joinRows (book := book) (width := 11) safe4 0 [0x110221c3b8870561dc488870ee21c3b82110e1dc108871061dc4382310221c3b88110000443877042204418770ee1dc108770ee1f43b87b0ee1dc3b8770ee1d43b8210ee1dc108770561dc3e8770f61ea7e,0x44588b0ee21c4389111621c4588704622c4188704622c4187710e21c4588711621c1186000622c418870ee1dc458870461dc3d8770421dc3d88710e21c3f88704621c3a88704621c1188704621c1588705608c4488b10620ac0,0x111622c4087710c0144588711621c1188b10621c1188b1062044088711621c458870461880188b10621c4088111621c158810f608c4488000222c3d88710e21c3f88705608c448870ea21c1188705621c1188704621c1188b10620ad6,0x88b1161dc4388711621c1588b10621c1588b1061dc4388711621c4588600a22c4188712222c418870ee0ac3b88b10e0ac3b8850ee2444589f10e21c4387f10e0ac4387510e0ac4382b10e0ac4382b10e0aa89,0x87710e22c4382b11621c4588b10e0ac3c88b10622c4382b0f222c4188b11622c458791161e4458791161e44587910e1e43c88b11a22c4588b116229d9,0x8610fa1f43f87d0fe1f00387f0ce1d43e87b0f61fc3d8570fe18c3d87d0fa1f43e8730ce0143e87d0c21f155,0x10f61f43387d0f61d43d0090ea1cc3a87b0f61ec3d87b0f61843d87b0f61ec3d87b0f6184338610420114a,0x22343088d11a2344688d11a184468d11622c43388d1962344686111a2344686111a2c4658c711a2344688d1a2234308b118e2343d86100a234468b11622c43088d1962c44086316219c4687d0c216a73,0x10f21e43e8790f21e43c8790f61e43c87b0f232c4600b0f21e43c87b0f21e4658cb11a1843c8790f21e43c8791921e43d8810f21ec3c8790f61e43e8791962343c88d0f21ec468670f21ea52,0x44687519616c468cb11a19c468cb11a1d46585711a32c438750fa16c468cb11a2344688d11a2344387511a2c43a86711a2344688c0162345888d11a234588871622343a88710e2c4468b110e1d268,0x111a2344688d11a2344686711a2c43a86711a2344688d11a2346888d16219c468cb0ce16c4688d11a234688b10e62c46388d0fa19c0388d11a344468b10ce2343e86700e2c44686716219c4687d0ce01a7e,0x8cb19632c658cb19619c3a8cb19632c6587b196184658cb1963243e8730f40243e87c0221843e86601c03155] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_12 : SafeN bank3 12 12 := OneRow.joinRows (book := book) (width := 11) safe4 12 [0x10f21e43c8790f21e43c8cb192234438790f21e43c8790f61e4658790f61e46588d0f21e43c8791921e43e8791921e43e8770f21ec3c87d0f21f43c87d0f21f43e80711a1e4468670f21f4468670ec04a7e,0x21e4658791961e4658cb0ae1e4658791961f42d8791962c4318791961e4658cb0f21e43c8790f232c3c88d11a1e43c8cb0f21e43c87d0f22343c8cb0f21e43c8791621e43e8790f22343c88d0f21f273,0x110620c3e87f0fe03c4187f1060ac078070fa08c3f8830fe20c118931061fc3e87d0fa0840389f0fe1fc3a82b0560a976,0x220c4187d0fe1fc078070fe20c1580f1061f41187f1061fc4182002a20c3e87d0fa1f41089f0fe1fc3a82b0560a96b,0x43c8770f221c3c87d0ee204748790f21e43b8790f61e43b8790f62343c87d10e1dc3b88d0ee0643b88d11a1dc3b8210ee2c43b8770ee1dc1087710e2343b8770ee1dc3b8210ee2c43a8770ee08268,0x88d0fe2343a88d0f62346588d0ea1980f88d0fa2343d88d0fe21c3a87c03a2343a88d11a2344688d11a2c43a88d1062344688d11a1dc468b10422343d88d11a2c4438b10ea2343f87402a21c4301b1621d44687f1621d4430190e805ae1,0x43c8870f21e4438771d21e43c87910e1e43e88d0f21fc438790fa2344387511a2c44388b0ee2343b88d0ee1dc5888716221c4388710e0844388710e21c4382b10e21c438b10ea21c4382310e2c43a88710c08294,0x88d11a1d4468791961e44688d0f008c3c88d11a4143c8790f22343c87d0f22344688d11a19c4688d10e1d44688d16219c3c88d1062344688d11a1e44688711a1e44687b11a1e44682311a1e44688711a08a89,0x10f61f43e87f0fa1fc3e01d0fe19c3a87b0f61ec3f87b0f61843d87d0fa1f43e8730f60143e87d00e1843e82100e01976,0x10c2414338750ce1d47401f0ea1cc3a8670c2014308611d208c318610ce19c398210ce01c028210421cc3387304201176,0x43c8780461e43d8791961e43c8790f21e43d8791622343c8790f21ec3c8790f22343088d1061e4658790f61e43e8791961e43d8790fe234418cb0f21e43c8791621e43d8790f22344688d10218268,0x111a32c468cb11a1d43380511a32c468cb11a32c438750fa16c468cb1621d43388d11a2344688d11a21c3a88d1621d44687511a2344688d0ee2345888d11a234588871622343a88710e2c4468b110e1d27e] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_24 : SafeN bank3 24 12 := OneRow.joinRows (book := book) (width := 11) safe4 24 [0x43c8790f21e43c8790f21fc3c88d0ce234418790f61e4658791961e43f8790fa1e43f8790fe1f00e8790fe234418750f21e43c8790f21e4588790f21e43c8791622343a8790f22c43c88d0f21fa68,0x22044387710e0ac3b89110e1dc4387704221c4187704221c3b88704620443877102200128871061dc108810ee1dc3b8210ee1dc158730ee1dc3d87d0ee1dc3b87f0ee0843b8770ee0ac3b87d0ee1dc108770c21829f,0x222c4587710e21c4888b10e22c4302911620c4382311620c3b88710e22c4388b10e08c3000310e1dc3b88b0ee0843b87b0ee0843b87b10e21c4387f10e08c4387510e08c438230460644382310e08c4382304409a9f,0x8d11a221c4588b20e344458d111627c6888711622c6888b1a222c438870ce3444382b10e22c4588b1162780d0110462541090f04643c118ef044099d9,0x43c8790f21e43c8830f21e43c8790f21e43c8790f21e43c8790f221c3c8790f22344588b11627c3a01d0ea05c108930ea24c3a8130460c9b8,0x21e43c8790f21e43c88b1061e43c8790f21e43c8790f21e4418790f221c3c8790f22344588b11641c3a01f0ea254708930ea24c3a813122041c3,0x111622c3b88710e244458871162181588b10621c1188b1061dc4388711621c458870461844382311620c3d8870ee1dc458770421dc3d87704222c3d88710e21c3f88704621c3a88704621c1582311221c1588704621c118870ea1d2d6,0x21e43c8790f21e43f8790f21e43c88b11808c4681511a25c4602d11a0544691110e04113,0x88d11a234468751962343388d11a2343b86711a2c43387b11a2301688d11a234468770422345881511a20c4688d11a19c4687711a2c43387311a234588771621d44687d0ee1dc5886711a1f4588210ee0aa89,0x88d11a32c3a88d11a2343a88d11a2344387511a2c43a87d11a2344688d11a2344387511a2c43a8c711a2344688d1022345886711a1ec4688d16221c5887511a1fc438871621d44687f1621d4438230e80ba89,0x110221c3b8cd10e1dc4387704221c6587704221c3b88705620443877102200188871961dc108810ee21c118770ee1dc658770421dc3b8770ee1dc3e8770fa1dc3b8210ee0843b8770c618c3b8630ee1ca7e,0x43c8790f23343c8790f21e43d8791961e43d8791961dc438790f21e43c8790f61e8198791961dc438790f21e4658790f61e4648790f62343b8790f61e43d8790fa1e43e87b00e1dc3c87919632c468610ee0843b8630ee082c0] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_36 : SafeN bank3 36 12 := OneRow.joinRows (book := book) (width := 11) safe4 36 [0x10f21e43c0350f21e43c8790f61e4658790f61e4658810ee1e43c8790f21e43d87a0661e4658811021e43c8791961e43e87b00e1e4648790f6234408790fa1e43d8790f61e43d8810f21e4658cb11a19c40863042014408630f21ead6,0x8790f21e43c8790fa1e4658790fa1e46587710e1e43c8790f21e01a8791961e4668791961dc438790f21e4658790fa1e4648790fa2343b82b0f21f43c87d0f21f43c87d0ee1e4468670ee3343b8cd0f21f289,0x8790f21f43c8790f21e43c87d0f21e4658790f21f43c8791961dc438790f21e43c8790f21e43c8790f21e43c8790f21e43c8790f21e4468871621e1d9,0x22044387719a21c3b8870ee0844387704221c6587710e0ac408870ee2044003710e1dc108811961dc438230ee1dc3b8770ee3243b8210ee1dc3b8770421dc3e8770fa1dc108770ee184308770ce19c3b8770fa1f29f,0x22043b8e31022344088d1021dc408811023443188d1022043c8811021e43b8790fa234408611022001b88d0f21ec468771020845888110e2043b8811022044088711a234438b10c22043b8211022c43088710208a9f,0x44588b1021dc4303b11621c4588704622c4188607222c4188110221c4588711621c1188b1061ec438230c221c4088111621c118810f62041087b00e22c3d88710e21c3f88704621c3a82308e21c1588704621c1188705621c118870ea1d2ec,0x8810f21dc718811022301f8870f22043c87b1021e43c8811022040b8791021e43d88d1021d44088d11a1dc408210ee2c4408810ee2044388d0ee2044688d1021dc408210ee2c43a8811000f25d,0x8790f221c4388d10e2344388d10e2344587910e2301f88d10e1dc4382311a21c5888710e21c4388710e21c4388710e08c438b10ea21c4382310e2c43a88710e08a05,0x221c3c88711a21c468871161e43c87710e1e4438870ee05c468790ea21c3c8e911a21c3a88710e2347188d0ee1dc4688716221c4388710e21c4388710e21c438b10ea21c4389110e2c43a88710c0ea73,0x10f21e43c8790f21e43c0410f21f43c87b0f21d43b8870f21e43c8790f21ec3c87b0f21ec3c87b11a1e43c8790f21ec3c87b0f21ec3c87b0f21ec3c87b0f21ec3c87b11a1dc3b8730f21ec468610ee0827e,0x10f21e43e8790f21e43c87808a1e43c87b0f232c460430f21e43c87b0f21e465879196234308790f21e43c8790f23243c87b1021e43d8790f21ec3c87d0f232c468790f232c6588d0f21ec468670f21ea7e,0x8791961e4658790f232c3c8790f21e43c8cb0f2234468791961e46587919632c2b8791961e46587b1621cc3c8cb0f21e43c8cb0f21e465879196234308790f21e43c8791621e43d8790f22343c88d0f21ea89] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_48 : SafeN bank3 48 12 := OneRow.joinRows (book := book) (width := 11) safe4 48 [0x221c3c87d0f21dc3c8870f21ec3c8870f21f44687919621c3c87d11a1e46588711a21c4688711a21c4604311a234438b110e21c4388710e21c58887162219ef,0x43c8790f21e43c8790f21f4640490f232c468870f21e43c8790f21f43c8cb0f21ec3c8cb11a1e43c8790f232c3c87d0f23243c87d0ee1e43d8790fa1e43e8790fa1e43e87d00e2343c87919632c468670f21f4468670ec11ac0,0x10f21e43c8790f21e43c87d1041243c8cb11a21c3c8790f21e43c87d0f232c3e8070f01143c8cb11a1e43c8790f232c3c87d0fa01c3c8c90f21f43b8780821e43e8790fa1e43e8790fa2343c87919632c468670ec12c468670f21f2d6,0x222c4587710e21c158c310e22c4382b11620c4382b11620c3b88710e22c4388b10c1344588310e084458830ee1dc3b88b10e0ac3b8210ee0844589f10e21c4387f10e0ac4387510e0ac4382b10e0ac4382b10e0aa9f,0x10f21dc3c8870f21f43b8811d21e43c8790ee1e43d8790ee1e43d88d0f21f4430510ee2343b04f0ee234468770ee0843b8b10ee1dc3b8770421dc4388d0ee1dc4688d0ee1dc3b8210ee2c43a8770ee0827e,0x87911a2344605311a1e46587911a1e46588d11a3ac3c8790f22343c87b0f22344688d11a2343c88d11a2344686711a2343b88d1621d43c88d0f62344688d11a2c41087911a1e44682111a1e44687711a08289,0x88b11622c4588b1161e4458791161dc1588b10e22c4588705622c458870461e44588311621c1187911620c458791161e44587809e1e43c88b11a22c4588b11622a05,0x43c8870f21e4438771d21e43c87910e1e43e88d0f21fc438790fa2344387510e2c02b88d10e22c4388d0ee2343b87711a21c5888710e21c4382110e21c4388710e0ac4388711a234438b10ea21c4382310e2c43a88710c152c0,0x10f221c3c87910e1d82d8790f21e4438790fa2344387510e1e43e88d0f21fc438d00ae2344388b10e2344382a0a22344088111a21c4382b16221c4388710c1344388710e21c4388711a234438b10ea21c4305910e2c43a88710e08ad6,0x11021dc3b8870ee21c3b05b10e1d43b8e910e1d43b8870ee2041088110e1dc108811d620474887046204408770ee1dc338770421dc398770421dc6187b0ee0843b8210ee0843b8210ee1dc3b8730ee0843b8730ee082aa,0x21e43c8870ee0843c8790f221c3c87d11a1e4658870f21f44687919621c4688711a21c4688710e21c4687711a234438b110e21c4388710e21c58887162219ef,0x110e44c3b8770f21dc3b8790ee1e43b87d0ee2343b8771161e43c8780a0114408171000dc4084510204c4081910212176] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_60 : SafeN bank3 60 12 := OneRow.joinRows (book := book) (width := 11) safe4 60 [0x43c8790f21e43c9070f221c3f8790f21e43c8790f21e43e8790f21e43c87910e1e43c87911814c468171181744681511a054468130ee041b8,0x88d11a2348a88d11a2344388d1622344688d11a2345888d0ce2c44688d11a21c46867162234588871622343388b1062082b0490c40cc3181f0c604c108950c205a05,0x11161e44587911622c589150f222c45879116424898790f222c4590911a22c4588b11622c3c87910c16c438171c40d44381f10e04c4381910e041ce,0x8870f221c4388d10e2344587910e2344388d11621c4388d0ee2343b87711a21c5888710e21c4382b10e21c4388710e21c438b10ea21c4382b10e2c43a88710e0aa05,0x44688d11a2344691711a2344688d11a2344688d11a19c4688d11a22c5988d1622344688d1620c45881116017c5882f16204c3b81311a041b8,0x11a23443b8871141846888b13e344458d10ee1dc458d1116344458771161dc4f88b0ee22c4588b13e22c8d8310464640982f04604c11813046461ce,0x111a2344688d11818c4688b13e2345888d11a2344688d1622344688d16219c4688b11627c5888d11622c908310c64743191f0c647c118130c2471ce,0x22344688d11a2345988d1622344688d11a2345888d11a2344588d13e2c4468b111627c5888d11622c5b83116e0440982f16e04c118130ea041c3,0x88d11a2344688b1662345888d11a2344688d1662c44688d11a2cc4588c0c62c4468b11141945888d11622c5b83316e0447082f16e04c098130ea041d9,0x44688d11a2344688d11a2345988d11a2344688b11a2c4468771620c4588111620bc5806716204c4081311a04160,0x11162344588d1162344688b1162344588d1164245888b16222c4590911622c4588b10e0cc438112460bc4381310e04c4381310e041a2,0x44688d11a2344688d11a2344688d1620c4588b9162044588b91622e44391111a04108] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_72 : SafeN bank3 72 12 := OneRow.joinRows (book := book) (width := 11) safe4 72 [0x8b11622c4588b71922c4398b10ee1cc588d11623443987b1622c45c8b1162200338b11a22c4688f51622cc588b10ee2c4688b10e63443989f1a21dc688b11a22dc588670ee1dc6882b0ee084688731a21ca89,0x11662cc108670ea2c83706d1662d8358b30c21843a8b304611c0b8b7166184308210c218c598220d208c5b8750461d176,0x44588b0ee21c4388b10c1c4458b310e08c458b310e0844587710e21c45887046184438230c205c458b310e22c3b88b0ee0843b86110e08c3b8610ee22c4382b0462244382b10e08c4382310e21c4382310e1d44382310e1d2c0,0x111a2344607511a2cc4688d0ce234468770422345882111a2343386711a19c4686111a2344086111a2c44688d0ce23430877056234308b10c21883988d1662343088d0ee2345888d0ee1dc5888d0ee2327e,0x45887f162324588b11622c4438b71623445b8b11622c4588b110e2dc588d11622c4598c91622c4438b11a22c4688b71621845b84710e21c688b11a22dc5887516e11c438b11a22dc4382316e11c688b71a22da94,0x8b116e2c4648b11622c45888716e2c4688b71622cc588c91621ec588c91622dc438b702e05c5887b1a21ec588b71622c4438b11a22c468873162084438871a22c4688b71621d4438b11a22dc4382116c1ac688b71a22dab5,0x4588b7162324588b11622c4688b71623445b8b11662c4648b10f62c4648b116e21c5b82102e2c45b8d113e2c45b8b116221c588231a22c468873162084438871a22c4688b71621d4438b11a22dc4382316c1dc688b71a22dac0,0x8b10f22c4588b11622c4468791621e44b8b10f23245887916e1e4588b110205c3c8791622c4588d10e6234588b110e2c4688b11623445b88d1601e45888d1621dc588211622c231,0x11622c4588b10e62c4588770422c468821162344318b11662c4588631622c440863162344588d10c62c4598b10c62c43b8630fa2c4688b11621843e8770ee344588d10e62c4308631121dc3b87704218c688631a22daaa,0x88d11a2344688d11a2344688d11a2344688d11a19c4688d11a22c5988d1622344688d162114588171601ec5884316204c3b81511a041ad,0x111a2344688d11a2344589f11a2c03e88d11a2344688d1622344686711a2c44688b1162c44688b11627c228450c605c318430c647c119250c2471ce,0x22344688d11a2344688b1662344688d11a2345888d11a2344588c0fa2c44688b1162c44688b11a20c5b84516e05c228c116e04c0f8190ea0c9c3] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_84 : SafeN bank3 84 12 := OneRow.joinRows (book := book) (width := 11) safe4 84 [0x22344688d11a234468b11662344688d11a2345888d11a2344588d13e2c44688b1162c44688b11a20c5b84516e05c2284316e04c1181f0ea041c3,0x44688d11a2344688d11a2345988d11a2344688b11a2c4468791621145881716210c5884516204c4081911a04160,0x44588d1162344688d1162344588d1164244588b11622c4588d11622c4688310e114438171023044381310e07c4381f10e0c98c,0x4588b116210c588b11621dc108b11a2084588d116e2c43a8b10e6324588b1162204318b11a22c4588751922c45887716218c688c31622c4308630ee1dc688b11a21cc588750c611c3b8b11a22dc3b8230c611c688b71a22dac0,0x22344688d11a2343a88d11a234468b11621145884316225c588451622e44381511a04113,0x8b11623245b8b11622c45888716e2c4688b71623445b87d1622c4588b110e2dc588d11623445b8b31622c4438b11a22c468873162184438871a22c4688b71621d4438b11a22dc4382316c1fc688b71a22da89,0x4588b11621cc588b11621dc398b11a21cc3d8d10f62c43a8b11622c4588801062c46808116232c688b10ea2c4588d10ee344638b10ce344588770ee344338b10fa344398b11a219c3b8211a21da68,0x119632c6585b19632c6587d0b615c3987519632c658cb0f4214658210ea32c658c90fa31c3387d00e1f43987d04208176,0x43c8770ee204938790f21e43b8790f62343c8cb0ee1e43d8790f221c3c87c112230438870ee13c468770ee1dc3b82111a2343b8770ee1dc3b8b118e1dc3b8211622c43b8770ee0843b8770421da68,0x232c658cb0b615c658cb0fa16c658730ea32c658cb194230458cb0421d4658cb1921f4398670fa1f43987d0ce0816b,0x111a31c468c711a31c4688d11a2346388d1a22c4468cb18e2344688d11a2346388d1a22c44688d11a234588b116231c468cb18e16c4688d1a2234588c711a32c6385b1621dc588c711a1f46385b16231c6887318e16aaa,0x43c8d11a2344948790f21e4688790f61e43c8b10f024c68879106234688c71a22c4468d11622c4588d0122344588d10423445888d1a22c4588771a21dc688211a2344318d11a22c4638d11a023a68] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_96 : SafeN bank3 96 12 := OneRow.joinRows (book := book) (width := 11) safe4 96 [0x4468cb11a31c468c718c284468c711a31c468cb11a31c6585111a31c6888316027c4688d11a234688b116231c468cb11a2344688c13a2c4588b118e234658c6116234468d111a2c46388d1962c04d09916231c4609718c254688631a020aec,0x10f22344688c14a1e43c87911a1e46588d0f232c46879196234468c70f21e44688d11a1e44688d11a2344686711a1e44608d11a2344688d11a1e45808711a2c46387911a1ec588d10ee1cc468b118e1e4460a3102202aa,0x21e4658791921e43e8cb1b21e43e8790f61e4658790fa32c6c8791963443e8b30f21e43c8790f027c3c8781261e4688b10f21e43c8790f21e43e8d10f21f43c8790f21e4468b10f21e43e8d10f21f46887d0f21f29f,0x118e31c638c6148284639290e6314638c718e2cc308c50c6014638570a6184308c30c23146386324e3143085318630976,0x111a31c6385311a32c468c911a32c468c7196364468cb1a220c588c916231c6388d11a2344688d18e234688b116231c468c711a2344688d1622c45888d18e234468d111a2c4468b10ee2c4468c71a23427e,0x92b0ee1e43b8870ee1e43b8790ee1dc3c8790ee1dc4687610e144408cf10210c4082f1000dc400a710212155,0x11624ac3b8790ee21c3b8771621dc5887910e1dc158790f21dc3b8770f232c438b10ee21c3a88c112144408cf10210c4082f1002a440031102121ce,0x44688d11a4b44688d11a21c1588d1622348488d11a234468770ce2345888d0fa2344688710e2c44688710e2c43388d162218488510c633c318430c60bc108150c212210,0x111a2344688d11a2344688d0f22348488b1602ac5809316233c588431620bc4392f11a0411e,0x21e43c87816a1e43c8790f21ec3c8cb0f02cc3c8cb1021dc3c8790f21e43c87b0f40cc408810f21e43c8cb0f21ec3d0b10f23243d8550f21ec468810f21ec3c87b0f21ec3c87b1021e446861102188570ad1021ec318a30f21eacb,0x111a234460bb11a2344687710e2c43388d11a2344688d0ee1dc4688d1621dc5888d0ce1dc468b111a1f04c8510c633c318430c60b85c0b70c42b1ce,0x49587711a1dc3b8870ee2343b8770f21dc3b8b10ee1dc3c8770ee234588b0136144408cf10210c4082f1002f4400af1021218c] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_108 : SafeN bank3 108 12 := OneRow.joinRows (book := book) (width := 11) safe4 108 [0x10f21e43c0bf0f21e43c8790fa1e43b8870f21e43c8790ee1dc3c87911a1dc3c8790fa1dc3c88d0ee1984e8510c233c3d8430f60bc3d0b1262461ce,0x10f2234468791961e44687911a1e46588d11a2344687911a21c3c8871603045809f16233c588431620bc3b8d511a04176,0x21e43c8791961e43c8791622343c8790f21e45888d0f21e43c8790fa234468790f22c43c88d0ee19c6385118e33c648431920bc3d0c3092041c3,0x8790f21e43c8791961e45888d0f21e4658790f22c4468790f21e43c0c511a234418790f22c43c88d2542ec630a118e33c6484f1920b85a8d51c2041d9,0x43c8790f03243c8790f21e43d8791961e0638791962043b8790f21e43c8790f61e46587b0f21ec3d8811021e43c8791961e43d8791921ec2a8790fa234408790f61e43d8790fa1e43d8810f2234638c711a184400a71021ec318070f21f2ec,0x10f21e43c8790f21e43c8790f21e43c8790fe22c3c8790f21e44692b11a2c443875118294468cf0f213c3c82f0f00d43c0c91c6041a2,0x4588b11621cc588b11621dc398b11a21cc418b11621d4648b11622c4588801822c4680ab162344638b10c22c4588d10ee344588671a231c588cb0e616c3b8771a22c46887316232c68877042344638770fa1cc2d8d10e61cac0,0x119632c6585b19632c6587d0b615c3987519632c658cb0f624c658210ea32c658c90fa31c3387d0fa1cc3e82100e1f176,0x88d11a3246388d18e2344688d11a31c468d11622c4638c911a2344688d11a31c468d11622c4638b311a2344688d1622c4588c711a32c4688d1a2234588c711a32c5888116231c4687b18c32c688631a21ca89,0x43c8781a21e43c8790f21e0678790f03343c8cb1a22c43c8790f21ec3c8790f22343086111a184588cb0f21e43c8790f23243c87b1a21e43d8790f21e43e879196234588790fa1e43d8d10f21ea68,0x21e43d8790fa1e43c8790f21e0698790f21ec3c87d11a2c43c87b0f21ec3c87b0f232c3c87b0f21ec468610f21ec3c8790f21e43c87b0f21ec688790f61e43d8790f21ec3c87d11a1e43c87b0f21ec468610f21ea9f,0x10f21e43e8790f21e43c8781b21e4658781ae1e4460d50f21e43c87b0f21e43e8830f220c3c8cb11a1843c8790f21e4648790f61e43c8810f21ec3c87d0f232c3c8790f62343c88d0c21e43d88d0f21ea7e] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_120 : SafeN bank3 120 12 := OneRow.joinRows (book := book) (width := 11) safe4 120 [0x43c87b0f21f43c8790f21e43c0db0f21e43d8790fa344588790f61e43d8790f61e43d8790f61e43d88d0c21e43d8790f21e43c8790f61e43d8790f21e43d8790f6234588790f61e43d8d10f21ec468610f21ea94,0x22344688d11a2306f88d1183744688b1a22c46388d1922344688d11a23446861116234308b118e2343d8610a62344688d11a2c4688b10c22346588d11a1844588d0c22c46388d1961842b88b0f62343088d0f61829f,0x8b10f2324468791962c43c8b10f23243c8b10f23243c8b10f2324468791962c4588b11622345888d11a2c45888d11a2c4688b1162234588b111a2c06a8b11622c205,0x10f232c3c8c90f21e43c8790f23243c88d1621e43c8791921e43c8790f232c6488c1ba1e43c8790f21e43c8c90f232c640e31a21e43d8790f21e4648791962343c8791921e43d88d0f21ec468c71a03827e,0x21e4648791921e43c8790f21e464879196234588791961e4648791921e4658791961e46488c1be1e4648790f21e43c0eb0f23243c8cb1a21e06d8790f21e4648791962343c8791921e07488c1cc394468c70f033a9f,0x21e43c8790f21e43c8790f21e43c8790f232c3c8791921e43c8cb0f21e46488d0f21e43c8790f21e43d8790f21e43c8790f21e43c8790f21e4648790f035c468790f21e4648790f21ec460ed11a1e273,0x21e4658791961e4648c90aa1e46587919232c6c8791961e4648831a230c3c8cb0f21e43c8790f23243c8791921e46488d1621e43c8790f21e43c8cb1a21e43e8790f21e43c88d0f21e43c87d11a1e43e88d0f03429f,0x88d11a234468751962343388d11a2343b86711a2c43387b11a2307988d11a234468801e2234580ef11a20c4688d11a19c4687711a2c43387311a234588771621d44687d0ee1dc5886711a1f45882b0ee08289,0x44688d11a19c4687511a19c4688d11a1dc3386116219c4687f11a19c4682311a2344688d1003d4468b10422343f88d1962343388d0ce2343e8770422341088d11a2c43b8b10ea2343e8770421dc5886711a1f4588210ee082c0,0x10f21dc3c8870f21f43b8811d21e43c8790ee1e43d88d0f21fc3b8790f61e4430f91183dc3b8490ee21c688d111a1dc3b8210ee2c43b8770ee1dc1088711a1dc3b8770ee2c43a8770ee0843b8770ee0827e,0x88d11a2343388d0ea2343386111a2343b86711a2c43388d0fe2343388d0462344688d11a2007d88d1620844687f11a19c4686711a19c4687d0ee1f44682111a2345887716219c4687d0ee1dc5886711a1f45882b0ee082b5,0x8791622c4580fd11a1e4658b11623a43c8790f22c43c87b0f21e4468790fa2c4468b111a2c44688d1622c44686711a2c4588b116231c468b10c22c4468b10422c45888d1622c458877162084588b10c22c289] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_132 : SafeN bank3 132 12 := OneRow.joinRows (book := book) (width := 11) safe4 132 [0x10f22c43c8b10f2324588b12661e43c8791621e43d8791621e46488d1621d4468b11622c4468b111a2c4588d01562345888d1604045888d1620845888d162234588771621dc588211622c43a8b11603fa7e,0x10f22c45887821e2c43c8c91622c4998790f21e45887821a2c4588791922343c8331622c45888d162234468b1162234468b11623406088d162180858b111a2c4468b01f62c4468b111a2c0848b020e2c0828b1162184588b01e040ad6,0x43c87926a1e43c8791621e43c88d162234588811021dc408b01ee2c4408b10ee2c08988110044134,0x2234588c71621e4648791622c4589330f21e43c8b10f21f43c8b10f23243c88d11a2c45887311a2c4468c711a2c4688b11a21cc4688d1962c4588b1162234468b111a2c4118b111a21c5888716208c588b11603ca9f,0x8790c61e43e8790f21e43c87821a1e43c87b0f219c468b10f232c3c87b0f21ec3c8cb0f232c3c87b1a230c3c87b0f21e43c8790f21f43c87b1a22c4318790f21e43d8790fa2343c8790fa1e43d8810c21ec468611a218ab5,0x8790f61e4658790f21e43c87821e1e43c8790fa344588791961e43d8791961e4658791961e43d8790fa1f4588751921e43c8790f21e43c8d10f21ec3c8790f21ec3c88d1621e43c8d10f21ec6887b0c21e289,0x8790f21e43c87911a2343c8790f61e43c8c90f21e43c8790f21e0868790f21e4648790f21f4468b10f21e43c8790f21e4688790f21e4588790f21e43c87911a2c205,0x110e44c3b8790ee1dc3b8790ee22c588790ee1f4468770ee22c3c8761ec35c408dd10213c4084510204c4000110045176,0x2234439130ee1e43b88d0ee1dc3b88d0ee22c3c8770f22344387705622c3c8770ee22c418861f0364408df10213c4084510204c4003d100091c3,0x88d11a2349688d11a2c43c88d0f22343c87911a1e43c88d0f232c4688d0f22344688d1603f45884d16045c588431620bc3b81511a041ad,0x43c8790f21e43f87920e1e43c87910e0ac3c8790f21f43c8790f21e43b87d0f21e43c8790fa1e4438790f21e44388710e218800e30c237c3084f0c01cc3081304205210,0x22043b8e31022308e88d1021dc40881102204318811021e4408810f22043c87b11a204308811002f4468790f6234408802362c44086310221c408811022044088110e21c588611022008c8811621844388104440a9f] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_144 : SafeN bank3 144 12 := OneRow.joinRows (book := book) (width := 11) safe4 144 [0x43b8872261dc3c8770ee1dc3b87911a1dc3b88d1162c4588790ee1f4468770ee1dc3c8762103a4408df10213c4084510204c4011f100461b8,0x21dc431230ee1dc438770ee1dc3b8790ee1dc3c8790ee22c3b8770ee22c458762143ac408df100484408131004696b,0x43c8790f21e43c8791061e43c8790f222c418790f21e43c8790f21e43c88711a0444683311a0444684f11a114468130ee0618c,0x44688d11a2343c88d11a2343c87911a2343c87911a1dc4687911a1e446877160434588df1621145881310049160,0x111a2343c87911a1e4468cb0f21e4468790f21e44687911a1dc4687716043c588cf16020c588431620bc408d511a04176,0x8810ee38c4088c24e234408771022044088d11a1dc588811021e4408810f22043c87b11a20430877102084468790fa234408b110218c3b88710220440877102204438b116221c588611022008a88116218443877054442b5,0x88d11a2343388d0ea2343388d11a2343b8670c22c43388d0fe2343388d0462344688d11a1dc4988d1620844687f11a32c4686711a19c4687d0ee0844687d11a234588771621d44687d0ee1dc5886711a1f4588210ee0aab5,0x21e4588b11622c4588b111a2c43c8b11622c45888d162234468b1162234468b11623443988d1621845888d1622345888d162234588811621dc588211622c4308b116219a1b,0x43c8790f24dc3c8782521e43c87910e1e43c8790f21e43c87911a1e43c8790f21e44387911a21c7386b0f63943d8170f62543d811046041b8,0x10f232c3c8790ea1e4658790f22c43c8cb0f21e43c8790f21e09788d0f21e43c8790f22c43c8790f2234468b10f21d4398e71ca394398170e60409612b0ea041fa,0x10f21e43c8790f21e43c8790f21e43c87d0f21e43c8790f21e0948790f21e45887911a39c3c8e50f205c3c8110f22543c13110e041a2,0x21e43c8790f21e43a8791621e43c8790ea1e43c8790f22343c8790f21e43c8b111a1e49b87911a234399391d2394398170e6044748950ea041c3] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_156 : SafeN bank3 156 12 := OneRow.joinRows (book := book) (width := 11) safe4 156 [0x21e43c8790f21e43c8790f21e43c87d0f21e43c8790f21e43c8790f21e43c8791961e43c87d1621e44687911a1b43c84d0f205c3c8110f04cc3c81710e041ef,0x8790f21e43c8790f232c3c8790f21e43e8790f232c3c8790f21e43c8b10f21e44687911a3b43c1350f21343c8170f20443c81711a041ad,0x43c8790f21e49d8790f22c43c8790f21fc3c8790f21e43c8791961e4588790f21e44687911a1ac3c1370f21343c8170f20443c81711a041b8,0x21e43c8791961e43c8790f232c3c8b10f21e43c8790f21e43c88d0f21e43c8790f22c43c8790f2234468b10f21f46386b192134648171920443d8170ea041ef,0x43c8790f21d43c8790f21e43a8791621d43c8790f21e43c8790f22343c8790f21e43c8b111a1e4158791622343986b1ca394398170e6044101390ea041e4,0x21e43c8790f21e43c8790f232c3c8790f232c3c8790f21e43c8790f22343c87911a1ac3c13b0f21343c8170f20443c81711a04197,0x8d11a221c4588b22e3444513d1a222c6888711622c6888b13e19c458d111621c4388710e21c4588b11622c1983304605c1084f0441a4118190463b9d9,0x43c8790f24ec3c8790f21e43c8870f21e43c8790f22343c88d0f21f43c87911a1e4438790fa2343387911a21c9f86b0c24f4308170c23bc30003042059e4,0x10f220c3c8790fa1e43c8830f220c3c8790f21e43c8790f21e4458830f21e43c8790f222c3c1410f21e44688b11622c3a8330ea05c2484f0e81b43a81227c059fa,0x43c8791161e43c8791161e44587910e1e4458791161f44688b11a22c4588a27a22c4588b10e0cc438170ee13c4306f10e3bc4302910c509b8,0x43c8790f21e43c87911620c3c8790f21e43c8790f222c4193b0f21e4418790f221c3c8790f22344588b22e22c3a8330ea05c7084f0e85143a8ef122249e4,0x22344688b11a22c3c88d1161e4458791161e44587d1161e44688b11a22c4588b11622c4588b10622c4588310e0cc438170ee13c4307110e04c4305510c0a9ef] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_168 : SafeN bank3 168 12 := OneRow.joinRows (book := book) (width := 11) safe4 168 [0x8790f21e43c8790f221c3e8790f21e43c8790f21e4418790f220c3c8790f222c3c87911a0cc468171183fc468491181d4468130ee051ad,0x21dc4388628e22c4388b10e0ac4588711621c3b87711621c3b82b0ee1dc4388710e21c4388705621c438870fa1f48d86b1be33c1081704246410817046461ef,0x22344688c2922344688d10e0ac468b111a2344688d0ce2345888d11a234438870562c44688710e2c4468870fa1f49086b0c633c318170c6474108170c2471ef,0x44688d11a1d44688d11a2c44688d11a2344688711a0ac5888d11a234588870562c44688710e2c4468870561d43986b1be33c398170e6044108170ea041e4,0x111a2344688d10e1d4468b111a2344687511a2344388c2922c44688d11a2c44314b1622343f88710e2c4468872761d4399411a633c398170e60440b8170ea041fa,0x111a2344688d11a2345888d11a2344688711a2c43c88d0fa1dc3c8791621ac588cf160534588171620444081711a04176,0x110e2344387910e21c468790f221c3f8b110e2c43c8870fe21c438870f221c5887910e4ec3c8790ee504a18cf0ee05c3b8110ee05c3b81710e041ce,0x8790f21e43c8791961e43c88d0f21e43c87911a51c469450f053c3c8970f20443c89711a04129,0x21e43c8790f21e4418790f21e4458830f21e43c8790f21e43c88b1061e43c8790f21e4458790f21e44688b11622c3a8330ea05c3384f0ea1143a813046051ef,0x88d0ea2346588d11a2343a88d11a234438750ce2c43a88d1062346588d0f62343388d0ea2346588d0ea21c3a8202722343a88d11a234468810c22345886711a0844688d16221c5887511a1fc438871621d44687f1621d4438230e80bae1,0x8791061e43c8790f220c3c8790f222c418790f21e43c8790f21e4458830561e43c8790f221c3c8790f22344588b13e22c3a8330ea05c2484f0e81dc3a8f504624a05,0x8b116e2c4648b11622c45888716e2c4688b713e3445b8b11662c4648b11d22c4648b116e21c5b81702e2c45b8d113e2c45b8b116221c588d11662c468873162384438871a22c4688b71621d4438b11a22dc438cd16c514688b71a22dae1] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_180 : SafeN bank3 180 12 := OneRow.joinRows (book := book) (width := 11) safe4 180 [0x8b10f22c4468b11622c4468b111a1e45887829e2c43c8791622c44014d0f22c43c13b11a1e4658b1162344588d10e62345888d1622345888d162234588811621dc588211622c43a8b116219a5d,0x43c8790f21e43c8790f21e43c8790f21e43e8790f220c3c8790f220c3c8790f222c3c87911a0cc468171183bc468491181e4468f50ee051b8,0x8790f232c3c8791961e43c88d11a32c3c8790f21e43c8790fe2343c8790f21e43c87f1621e43a8790f22343c88d10e1d43e86a1a61443e8450fa0c43e1510ea0ca05,0x21e43c8790f21e43c8b111a1e43c8790f21e43c15911a1e43c8790f21e0ab8790f2234468b110e1d4398fc1b63ec398450e63e0aa1530ea0c9c3,0x43c8790f21e43c8790f21f43c8790f21e43c87d0f21e43c8791621e4588870f23f43c8fb0f21143c8f90f01043c15b10e0c98c,0x111a2343c88d11a1e44688d11a2343c88d0ea2343c8b111a1e44615f11a1ac460df11a114468311185745881111a0c976,0x10f21e4648790f21e43c8791921e43c8c90f232c468b10f21e43c8c90f21e4648cb0f21e4658cb11a1843c8790f21e43c8791921e4658d10f21ec3c8790f23243c8cb19201c468790f21ec6488d0f21ec468c71a0582aa,0x8cb19632c658cb1961f42d9490ce1d4658cb196328b3165194574658cb1963248687d0e6198a987d0fa1cc3e8730f858981,0x21e43c8790f21e43c8790fa1e82488d10e1e43c8790f21e43e8791961f0b88782de328b68791962343c8790f21e4658790fa1f0b58791921f4868790fa1dc3c1550f21f43c87d0f21f43c87d11a1e4468670ec5a43b8730f21f2cb,0x111a2344688d11a2344387f11a2c43a88d11a2344688c2f62345888d11a234588862f22c44687510c5dc438b111a1fc3986a1ca144398450e60c0ba1730ea0c9fa,0x21e4468b10f21e44388d10c60c5887910c55c5888710c6044387910c5fc3c88710e234588b10ee1a8738510ee1143b8310ec5f43b16910e0c9c3,0x10f21e43c8790f21e44688b0f21e43c8790f21e43f88d0f21e43c8870f055c3c8790fe2343c88d10c6043e86a1d61443e81f0fa0c43e16b236461ce] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_192 : SafeN bank3 192 12 := OneRow.joinRows (book := book) (width := 11) safe4 192 [0x10f21e43c8790f21e44688d0f21e43c8cb0f22c43c8790f21e43c87f1621e0ac8790f22343c88d10c60c6486b192144648451920c43e171242471ce,0x43c8790f21e43c8790f21f43c8cb1961e43e8c911a21c3c8790f21e43c87d0f232c3c87b19615c3c8cb11a1e43c8790f232c3c87d0f23243e90d0f21f43b8782b61e43e8790fa1e43e8790fa2343c879192324468670f21f43b8730f21f2ec,0x110e2343c88d11a21c468790f22c4438b10f221c3e88710e21c3c8870fa1e43c87910e32c3c8870fe234588870ee1a8768510ee1143b8310ec12c3b18510e0c9fa,0x8791061e43c8790f220c3c8790f222c418790f21e43e8790f220c3c8790f21e43c8791161e44f8790f22344589f11622c3a8330ea0c87a0850ea1143a8ff04627205,0x43c8790f21e43c8830fe1e43c88b1061e43c8790f21e43c8790f21e43c8791161e0c68790f22344518b11622c3a8330ea0c87d08b0ea1143a902310619e4,0x1116344458791161e43c8791161e4458791164244688b11a22c4590911622c4588b10e0cc438331002344384510e40c4304d10c639a2,0x44687911a2343c87911a2343c88d11a1dc4687911a20c4687911a1dc461911620cc58811160304588451620444081911a0418c,0x21e4588791621e4648b11623a43c8790f22c43c87b0f22c43c8c911a2c43a8b11622c4468b111a2c45888d11a234588d10422345888d162234588211622345882b1622343b8b11621dc588211622c43a8b116064a9f,0x10f21e44688d0f21e4468791961e43c8790f22343c87f0f21e43c88d11a2c43c88d11a21c4687f1621ac581611603f4588451620c44005311a041ce,0x88d0fe2343a88c33a2346588d0ea198cd88d0ea2343388d0fe21c3a1982e62343f88d11a2344688d11a21c3a94b1621d44688311a2344688c32c654468b10322343d88d11a2c45b8871621d44687f0e861c438871621d44687f1621d4438230e80bb0d,0x43c8870f21e4438763521e43c87910e1e43e88d10e1d4438762fa2343c87f10e1d82b88711621c4688634c694461a311a2044088d10e218d08b110e2dc4388710e218c488710e21c4388710e21c5887510e218cf8871621d44388704440aec,0x21e4418790f21e43c8830f21e43c88311620c3a8790f21e43c8790f222c418790f21e43c8783621e43c87911a228d788a35a22c3a8330ea0c8820950ea1143a8fe3562721b] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_204 : SafeN bank3 204 12 := OneRow.joinRows (book := book) (width := 11) safe4 204 [0x22344588d1162c4458b10ea1e4458790ee1e4458791146e44688b11462c4688b1146dc4588a36a22c4588b10e0cc4383220c25c4384510e3fc431b310c679ef,0x43c88b0f21e4458863761e43c8791161e43f88b116344458770ee22c4588a31622c4588b11622c451b710e4688509d10e07c4391b10c681b8,0x43c88d11a1e44688c37e1e43c87911a1e43f88d11a1e44688d0f222c468791186344687911a22c461b9162484581bd1621145892110c699b8,0x43c8790f21e43c87911a2343c8790f21e43c8790fe2c43c8790f21e43c87f1622343a8790f22343c8870ea1d43e86a21a1443e8450fa0c43e1630ea041e4,0x111a2344688d0ea234468b111a2344687511a2344388c37e2c44688d11a2c4431c111a1fc3a88710e2c4468b110e1d439941264284398450e60c8d419b0ea041fa,0x10f21e43c8791961e43c88d0f21e43c8790f21e43c8790f21e43c88d0f21ac3c10f0f033c3c8450f20c43c19d11a04176,0x43c8870f21e4438763861e43c87910e1e43e88d0f21fc4387630a2343c87f10e2344688716221c4588711a1dc4686711a2044088d10e2c4438b710e21c4388631e21c4388710e21c438b116221c5887510e21c118871621d443887044442ec,0x21e4458791161e43f879116234458791161e44587910e1e44688b11a22c4590911622c4588b21222c4588b10622c4588310e0cc4383222428c4384510e3fc4305910c0e21b,0x44388d11a21c4388d10e2344382b16221c5888710e0ac6887910e21c4388716221c588870ee5049a0a50ee1143b8330ec16c3b1c310e041b8,0x8790f21f43c8b10f21e43c8790f21e43c8790f20cc3c9470f03443c8450f20c43c02311a04129,0x44688d0f22344693b11a1e44688d11a2344687911a234468b10f22343c88d0f22344388d1605845813716045c5807b16017c3b05d11a041b8,0x222c458810ee218e388b10e22c4382311620c431b311620c4088110e22c4388b10e08c1000310e2044088b10e08c4087b0464944011f0f42dc4587b10e21c4387f10e08c111c510e1d41184710e08c4382310e08c4382310e08acb] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_216 : SafeN bank3 216 12 := OneRow.joinRows (book := book) (width := 11) safe4 216 [0x21e43c87839a1e43c8790f072c3c87710e1e43c8790f21e43e87d0ee1dc3c87911a19c3c88d0ee2343c87d0ee1e0ca1650c205c308190c204c3d0b63902b1ef,0x10ee21c891cf0ee1e43b87710e2c43b8790f21dc3b8790f21e43b88d0ee1dc3b87832c59c408171023544081910204c4011f100461a2,0x44688d11a4544688d11a21c468b111a2344688d11a2c43e88d1622344688d10e0ac468b111a2c4438b111a19ca59490c6534318950c604c100030c2059e4,0x10f220c3c8790f21e4418790f21e4418790f21e43c8790f222c418790f21e43c8783a61e43c87911a2cc4588b1147443a1730ea05ca794f0ea2743a8123560c9fa,0x8791161e43c87911621c4587839e1e0e58790ee1e44688b16622c4688b16622c4588b11622c4589f10c664438171aa3544381910e04c431b310c679d9,0x10f21e43c8790f21e4458830f21e43c8790f220c3c87911620c8a8790f220c3c8792247343c8790f22345988b11622c3a19b0ea05c708d50ea0643a81238e041fa,0x10f21e43c8790f21e43c8791061e4468790ee1e43c8790f21dc3c88d1186744681711a354461d511a0644681310204176,0x4688d10ee21c451d91a222c6888a3ae3443b877116344458d111627c3388b0ee1dc688770fa3444588b1163145988b116278d016b0460588d0b10460641181304646210,0x21e43c8783b61e43c8790f21f43c87710e1e43c8790f21dc3b8790f21e43c87d11a1dc3c8790fa1dc3c8770fa1f0d116d0c205c308450c204c3d818172139ef,0x43b8872261dc3b8790ee1dc3b8790f21dc3b8790f21e43b87d0ee2343b8770ee1e43c8783485bc408171002f44084510204c40819102121b8,0x43c8790f21e43c1df0f21e43c88a3ba1e43c8790f21e43c8791161f4338790f21e43e8790ee1f43e8790f222c4f88b116228d31710c205c309250c24943081304647210,0x21e4458791161e43f8791161e4458791147743b8790f222c451d711a22c5988b11622c4588b11627c3c87910c5f4438162382cc4381f10e04c4381910e0c9ef] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_228 : SafeN bank3 228 12 := OneRow.joinRows (book := book) (width := 11) safe4 228 [0x88b0f222c3c88b11621c8a88b1161e4451df2261e0ed8790f222c451e111a22c5988b11622c4588b10c6a4438171c42d44381f10e049ad,0x23446887710e22c6888b13e344451e31a21dc3b88b1a222c688771a222c3b89f0ee3444588b13e22c4588b10620c0f81f0460589084304604c11819046461ef,0x22c4688791a2344688d11a2344451bb114518910bf11479445061114760e7,0x21e43c8783ce1e43c8790f21f43c8b111a1e43c8790f22c4468790f21e43c87d11a2343c8791621e43e8770ce198de8510c233c3d8430f647c3d9250c2471ef,0x10f21e43c8790f2344461bf118524461e71187a446063114778c6,0x8790f21e43c8791061e43c87911620c3f8790f21e43c8790f222c4182b0f21e43c8790ee1f43c8790f22345988b11622c3a1630ea058920c30ea07c3a81304604205,0x111a2344688d11a234458b311a2c4598b711a2344688d1622dc4688d11a22c461e91623244688b1162c44688b11a20c5b84516e05c6984f16e04c0f8190ea041fa,0x11a2344688d11a2344451c111452c890c51147ac45065114780c6,0x44687911a2344687911a234588670f22344688d1621dc4687911a1e44687716033c5814d16020c5884516019c401d511a0418c,0x21e4458791161e43f8791161e4458791161e4438790f222c4688b16622c4588b11622c4589f11a2343c87910c6144381624c31c4381f10e04c4381910e0c9ef,0x88b0f222c3c88b1161e43c88b11a22c4587910e1e43f8790f222c4688b16622c4588b11622c4688d10c70c438171c43244381f10e04c4381910e041d9,0x44588d1162344588d11a2344388b11a22c4688b2121e44588b11622c4588d11622c4688310e1144381728613c4381310e07c4381f10e041b8] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_240 : SafeN bank3 240 5 := OneRow.joinRows (book := book) (width := 11) safe4 240 [0x22344687911a2343c87911a2343c88d0562344688d1620cc589451607b4588431622e43b81511a0413f,0x111a2344688d0f22344687511a2345882b11a2343c88b160344581ed16053c588451622e44302d11a0414a,0x43c8830f21e43c8791061e43c87911620c3c8790f21e43c8790f21e43c8790f221c3c8790f22344588b11627c3a0070e84e4498930ea24c3a813046041e4,0x22344688d11a2343c87911a2344686711a2343c88d11a1e44682b11a1e4468871603345813b160204588451623d43b81511a04197,0x10f21e43c8790f220c3c8790f222c4187f0f21e43c8790f21e4458830fa1e43c8790f221c3c8790f22344588b13e22c3a8330ea05c100cb0e81fc3a8ff046249fa] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
theorem safe3 : ∀ i t, bank3 i = some t → ¬Possible full target t := pageAfter (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe c3_0 c3_12) (appendSafe c3_24 c3_36)) (appendSafe (appendSafe c3_48 c3_60) (appendSafe c3_72 c3_84))) (appendSafe (appendSafe (appendSafe c3_96 c3_108) (appendSafe c3_120 c3_132)) (appendSafe (appendSafe c3_144 c3_156) (appendSafe c3_168 c3_180)))) (appendSafe (appendSafe (appendSafe c3_192 c3_204) (appendSafe c3_216 c3_228)) c3_240))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2_0 : SafeN bank2 0 12 := OneRow.joinRows (book := book) (width := 11) safe3 0 [0x2098048250420800382b0420ac1080305603c1080305603c1282905209c148270500141380b05000c1380b0420941282304200c128150480041181b0420841080704200c1080504200c1080304200c1080304200a9f,0x21600d8570b615c2d01802e1680a0130ae1642c858022030078590ae15c2a8090720d8068090120e4048370100296b,0x21d01887405e180168670ae19c028360561d40286706e1d40382100a0201487500e180138670ea19c3a0240461d4398150ea064338610c2180108230c6064308090ce19c398210e60143380700807c108210e6014338070e601410803008072f7,0x4408870ee21c1587712221c3b8870ee0844387704221c4187710e08c408870ee2043b8211021dc108811061dc3b8770421dc3b87b0fa1dc3b8770ee1dc3a8770421dc3b8210ee0ac3b87c0400440c81704a0541281504a04c120010480caec,0x8831060843e87e07620c3f8830440e44187b0f61fc4187f1061fc3d87b0f60843d87f0fe1d4118230440d81101707e2544989307e24c1f81206a041d9,0x44588b0ee21c4389111621c4588704622c4188704622c4187710e21c4588711622c4186110e1dc3b88b0ee0844587b0ee0843b87b10e21c4387510e08c4387510e08c4382310e08c4382b10e0ac118880480641489504a0541481505204c140030500f318,0x8791061e43f8790f21e01f8790f223c3c8790f221c118790f21fc3c8830f21ec3e8070f220c4387b0462643c8830f21fc3f8790f21e43c8870f61e43c8790f61e43c8870461e43c87911a21c4388604c06c328150ca25c328150ca054328130520430d,0x8831061f43f87f01e20c3f8830fa08c3f8830fe20c110391061fc3e87d0fa0841087f0fe1d41582b0562240202913a05c4d89b00a26c028130060c9d9,0x8831061f43f87f1060ac078830fa23c3f8830fe20c4803b1061fc3e80f0fa1f44889f0fe1fc3a82b0560ac0202b03205c3481500a0540281200e041d9,0x10f21e43c87f1061e43e8790f21e43b87d0f21e43c03f0f21f43c8830f21e43c8790ee0843c8790f21e43e8790ee1e43c87f0f21f43c87d0f21f43b8210f227c3c87911a1dc3b8770c00b40c8170c2054300410c20543081304a042d6,0x43c87d0f21fc3c8830fe03c3c8830f21fc3c88311620c1580f0f220c3c8831061e43c8791061e43c87911620c3c8790f21e43c8790f222c418790f21e43c87910e1e43c87911a22c4588b0ea0643a02f0ea284338150ea0543a812012042ec,0x10f220c418790f21e4418790f21e4458830f21e43c8790f21e43c88b1061e43c87d0f21ec3c87f0f220c3c87f0f220c458830440e43c8830f21e43c8791021e43c87911a22c4588b0e80c43a8170e810c0a8150ea0543a81304e042d6] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2_12 : SafeN bank2 12 12 := OneRow.joinRows (book := book) (width := 11) safe3 12 [0x22902687a0961f43d87d0f60243e85b0f60243e85b04a084528a514a2945204914a1645204714a164128290f61ec3d8570f60243d8550f6024308250f60243d8090f60243d80904a1ec30837048114128a30f60229f,0x229c3b88104a1dc108811521dc408771020943b8671020943b8671020943b8211020943b82914e1dc408a714c1443b865102094538651020943b8291021ec408251020944087b1020943d809102194128151020941204f1021943d809102204408611020944086310209440821102094408251020944082510209440825102084408210be00c408250480cc408250be1244082104a00caf,0x221c1488715a29c408760b221c3b8870ee0a4438750ee0a4438750ec15c4382314e294538a50ee094438a50ee294438290ee0a41281710e1d45283f0ee0a4528ab10e1d41483f0ee29c538870ee0a45386514c1544386514e094538250ee1dc3b8670ee0a43b8730ee0a43b8290ee0a43b8290ee0a43b8290ee0a43b8290ee0a43b8290e60fc3b8290500f43b8290e60fc3b82905014caf,0x22943d87b0fa1ec3e87a0ca1f42d87a0c61f42d8600c21ec528a50fa1ec048a40be2902e87d01a1945287b0f61ec2b87b0121ec2a87b0120945205b0f60243d8090f60243d8090ca1ec308370f6024308370f60229f,0x44387d10c1d4408a50ee1ec3b8210481cc4387b0ee2944387d0ee0843d80910e1d43e8070ee0843d80910e1d43e8071021dc3b8870ee21c3b07110e1d43b06f10e1d43b82910c1b43b88110221c3b8211001ac4006910e08c408251020943b8770ee19c3b8210ee1cc3b8210ee0843b82104019c3b8210ee0843b8210ee0843b8210ee0843b8210e60143b82104200c3b8210e60143b82104200cd0,0x4408870ee21c1587712221c3b8870ee0844387704221c4187710e08c408870ee2044007710e1dc108811061dc3b8770421dc3b87d0ee1ec3b8770ee1dc3b8750ee0843b8770421dc158770fa1dc3d87a0d01702a81704813c1284504a04c1281504a12318,0x21e43c8780f21e4418790f21f43c8850f21e43c8770421e43c87b0f220c3c8790f61e43c8790f21dc3d8790f21fc3c87b0f21ec3e8070f21ec3b87b0421e43c8790f61e43b87b0f21ec3c8790ee1dc3b8760d417c328170ca054328150ca0543281304a04323,0x111622c3b88710e2444588711621c1188b10621c1188b1061dc4388711621c458870461803d88b10621c3b87711621c118770f61dc108770f621c438870fe21c118870ea21c1188704621c1188705621c1582311222c418820dc18c148ab04811c1481f05204c148150520435a,0x44588b1021dc4307d11621c4588704622c4188704622c4188110221c4588711621c118620f622c41887102204458870562043d8231122003b88b0f621c438870fe21c1582311221c3a88704621c1588704621c1188704622c418820e0194148160a01241481f05204c1481905204370,0x222c4587710e21c4588705622c4188705622c4187710e21c458871162183e88b10621c4888b10621c3b82b0ee22c4382b0ee2143b89111627c4388710e1fc4382b10e1d44382b10e0ac4382b10e0ac4382b0401c82c81715012c1081f04204af7,0x87710e22c4382b11621c4588b10e0ac3c88b10622c4382b0f222c4188b11622c458791161e4458791161e44587910e1e43c88b11a22c4588b11622c4307f10c1d4438ad0ec1344381f10e04a5d,0x22344688c1022345988d11a19c468b511a1dc1088d1622344686111a2cc4688d0c2234468810c22345888d11a1d4468611621843188911a19c4688d0ee184398b111a1843b8771622343b8770660c42f8110be04c2f8af0be04c128130ca042f7] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2_24 : SafeN bank2 24 12 := OneRow.joinRows (book := book) (width := 11) safe3 24 [0x4598b211619c3a089166088438b316e2cc308610ea2cc5b8b30ea1841186010a18c308b704420c5b87504608c1983107a0440982f07a04c0981307e041e4,0x111622c4087710c2344588704622c5988704622c598871162044088711622c5986110e22c4388110e08c4086110e0ac408610462244388110e2dc4382310e2dc4382b0462244388710e08c4382310e08c4382b0660c4148110260bc1481305204c148130520432e,0x88d1662343a88d11a2304788d11a23c468870462345888d11a1d4468b310e1841584111a2cc5886116e11c4687511a1d43a88d11a2043088d1622344688d0c221c4686116223458887162234438870660c42f8130be0442f8b90be04c148130ca0430d,0x8b316619c3a8750822cc5b8b30ce08c3a8b304421c598b71661d43382b0422243986716e0ac5b8750560ac1a8310220440982f06a04c0181300a041d9,0x8b316619c3a82b0822cc5b8b30ce23c3a8b2118224598b71661d4338410562d43986716e0ac5b8750560ac1a8330220443482f06a04c0981300a041d9,0x111a234468751662343388d0ee19c468b111a2344608f11a19c468b311a2344008b11a2c44688d11a1dc468b111a19c4687511a19c3b82b11a0845887311a19c588771622343b8770c60c4088110c60bc310910c604c128130c2042d6,0x44686711a1d4468b30ea104468b31162cc1584111a2cc588b711a2cc468b31662344688d166234458b311a2c44688d11a2344688b1662345888d11a2344588d1622345888b1622344588b16e0445b83316e0443982f16e04c098130ea042ec,0x111a2cc5988d11a2345988d1162cc468b111a2344688d11a22c5988d1622344686711a1844687511a2cc458b304421c468b31622dc468b311a2344588d1622345888b1622344588b16e0c45b81116e0cc0982f16e04c138130ea042d6,0x116e05c5b84c13e18c398b70502745b89e1362dc4f09916e1142f8bd0be25c398bd16e0f41483d02e05c5b83d13e06c5b83d0be17c1485f1762dc5d8390bc25c1482913e1cc4f83d0e60fc1487313e0f41409507824c4f83d13e0f2d6,0x22344688c1462345988d11a19c4688d0ee084468b10422344686111a2cc4688d0c2234468810c22345888d11a1843380511a1845886311a2cc4686111a1dc308731622343b8771622343b87708a1142f8170bc2842f8bf0be04c128150ca042f7,0x4598b215619c3a8b30442a4598b614e2cc308610ea2cc5b8b30c21841186014a18c598230462dc3a8230ea2642284507a05c2284307a04c0f81907e041e4,0x111622c4087710e22c438231162cc438231162cc430ad1162044088711622c5986110e22c4088b10e08c4086110e0ac408610462244088b10e08c4382310e0ac4382310e21c4382310e1d44382b10e08c3a89908a1141481708a10c1481305207c1481f0520432e] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2_36 : SafeN bank2 36 12 := OneRow.joinRows (book := book) (width := 11) safe3 36 [0x88d1662343a88d11a2305888d11a2344382311a2c41188d11a1843380511a2cc43861056104468b31622dc468b311a1d43a88d11a2043088d1622344688d10e234308b10c6234438871622344388d08a1142f0af0be25c2f84f0be04c148150ca0430d,0x11662cc338750ea2cc1584116619c118751642b0538b316e2cc33867056084398670560ac5b8750561d41a84413605c228c106a04c0f81500a0c9ce,0x8b316619c3a8751662dc208b30ce08c3a8b30442a4598b716619c3382b042224398b30560ac5b8750561d41a84413a05c2284306a04c0181f00a041d9,0x111a23446875166234468770ce2345886711a234460b111a19c468b311a234400ab11a2c44688d0ce2343b88d1622344686711a19c3b82b11a0845887311a2cc3b8771622343b88d0c61104f8170c610c318450c604c128150c2042d6,0x44686711a1d44687511a2cc458b3056104468b31622cc5b84111a2cc468b31662344688d11a22c5988d1622cc4688d11a2344688b1662345888d11a2344588d1622344588b1622344588d16e1145b84516e1343984316e04c0f8150ea042ec,0x111a2cc5988d11a2344688b166234588b311a2344688d11a22c5988d1622344686711a1844687511a2cc458b30442a4468b31622dc468b311a2344588d1622344588b1622344588d16e1145b81716c2cc2284316e04c138150ea042d6,0x231c288c619231c2986e18e31c298c70de31c2b8610a6164288c70ae30c0587218a31c638c718c308608c617e1cc620bd18e13c638c71661846286318a14c638570a42ec308611861846285318e15c310b918a14c308090a42dc618391842d2f7,0x4408870ee3344387710e1dc108871961dc108870ee21c1588110e1dc4088019a21c6588019621c3b8870461dc3b8771921dc108770ee1dc3b8770fa1dc3e8770ee0843b8210ee1dc338661721442784d04a10c1282f04813c1204504a122ec,0x4588b116234c588b11621dc108b11a22c0688d10c62c4658b11622c4588810c62c4588611922c4588d10ee344588d118e2c43086219e1dc3b8d10c62c4688611621f4688771a219c3b82017e1445d8cf17610c5d82f04a0542f8490be122ec,0x4658cb19437c658cb1961e86e8cb0c436c658cb19632c3186119632c6487a1b231c3087b0f618c3d8601ac350608510de33c5e84317a0b8698d5092041e4,0x10f21e43c0e30f21e43c8790f61e4658790f61e4658810ee1e43c8790f21e46587b1022043c8790f23243c87b0f23243c87d0f601c468810f21ec3c87b0f21f43c87b1021e44686110032c4686710218c10804186144328cf14a10c5282f148124520e10920432e,0x88d1962343a88d0ea32c2d88d1962343388d19621c3a87d0b62346588d11a2343a88d11a2344387511a2c43a87d11a2344688d0ec36c468b01a22344688d16221c5888d0fe21c438b111a2c44382b0e4394390c509e134398430e60bc108150ce0430d] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2_48 : SafeN bank2 48 12 := OneRow.joinRows (book := book) (width := 11) safe3 48 [0x8cb19632c2d8cb19632c3987519632c658cb0f4374658210ea32c658c90fa31c3387d0fa1cc3e8670420142985109e1342a8430aa0bc040e7092041d9,0x8cb19632c6587d0b632c3987519632c658ca1c437c658d30ea32c658c90fa31c3380f0fa1f43987d0ce334290c709e1342a84f0aa0b8258150d2041d9,0x43c8cb19616c3c8cb0f232c3c8cb0f232c3e85b0f232c5887311a1d43c8cb1961e4658790f21e43c8cb0f22c4468790f21e43c8791961e45888d0f21e43c87911a2343c8791621e44688718e13c630c918e134648431920b8268150ce042ec,0x10f232c658791961e43c8790f232c3c8b111a1e43c8790f21e4658791622343c8cb0f232c3c8cb0f232c3c8cb0f43743c8cb16218c468750f21e43c87911a2343c8791621e44688118e144638cf18c3a4648431920bc52815092042d6,0x8c917a3207e8c9192324640fa1f2324410f719215c5d0f5192364648bd1922f46485914a164648d70c83cc648bd192324418a510615464859176290788a514a20c5e8c90b219452883012290778651483b45986f1483aab5,0x22c08a8b10c62c4318a42262c4398c90aa2c43185f1b62c43d8b114a2c43d8810c6290888b10f63443188317a2c43387b0662c4318b021e2c4588b1160430858b11a0424588671a218c5884916231c5886316218c58861102184581071a218c610e5162184318371622c4688811a21cc588611a218c588610c4414408811a218c588611a218c588611a2084401031a218c408250c4404688630c60dc688630c43fd07,0x4408870ee21c1587712221c3b8870ee084438830ee0844387710e08c408870ee2044011910e20c4011710e1dc3b8770421dc3b82b0e61dc398770f61dc3b8770ea1dc108770ee1dc158770fa1dc3b8202043bc248dd04a13c1284504a04c120010480cb18,0x22344688c2362346588d1222344688d0ee084468b111a0ac4686111a32c4688d11a2344086111a2c44687b11a32c4686111a1843e80711a1f4588610ce234468770ee2c4468770ee2c43088d1621843b86020e35c2f84d0be28c2f8bf0be2bc128150ca04323,0x44688d11a2343388d1c22344688d0ee084468b10c22344188d1962343088d11a234468810c22344688d11a1844687711a2343d86111a234588771621d44687b0c04743b87716219c4687b1621843b8202103dc2f8df0be13c2f8450be04c128150ca04318,0x88d11a2309488d0ce2347088d11a2344012711a2c43088c24a2343088d0c22344688d11a2c43088d0f62346588d0c22343088d0f62043d88d0c2234468b110048c5887511a1ec408811621844687b162184401202143e42f8df0be1142f81223e3530d,0x22043b8e31022344088d1021dc4088111a234408810f2204408791021e43d88d1021843b8790fa2344086116220458877102084438811022043b88110221c438b10c22044011710e2c4308810ee080860fb14e37c5384514e04c5305114c4aaf7,0x88d1962343a88d11a2347088d11a2344382311a2c43088d11a32c468cb11a1843380511a32c438610fa16c468cb1621843188d11a234468810c22345886111a19c4688d16221c5888d0f621c438b111a2c44382221c3f42f84f0be37c2f84f0be2e4148150ca04339] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2_60 : SafeN bank2 60 12 := OneRow.joinRows (book := book) (width := 11) safe3 60 [0x8791061e43f8790fe1f43c87f0fe03c3c8830f21f43c88310e1fc1580f0f220c3c8790f21fc3c87f0f21fc3c8790f221c3f8790f21fc3c8790f21e43c87624a1e43c8790fe1e43c8870f20ac3c87911a21c438870ce044338330221343384f0ce1143381304205339,0x111a2344686711a1d44686711a234468b10ce2343f88d0ce2341188d11a2344688024e2345882111a1fc468cb11a19c4686711a1f43b87d11a0844688d1621dc5887511a1f43b87716219c4687d1620ac3b8210c44442484d0c6114318130484b302,0x111a2344686711a234468770ce2345887b11a1fc4686711a32c4688d11a2344012911a2c44687f11a32c4686711a1f44687d0ee1f44682111a1fc3a88d11a2c43b8b111a1dc3b8b10ce234588770c444c2484d0c42d4318430c60bc128150c204302,0x22344688d11a2344688d0f22344688d11a1e44688d0ce2344686111a2344688d11a2009388d11a2c43087911a1fc3c88d11a1e43c88d11a1e44687911a2045811516237c5812f1621145881314e05273,0x87b0fa1989b87d0f61f09a1330fa1cc3a87b0f61ec3d87b0f61843d87b0f61ec3d8730f61e89887b0c219c7386b1ca3941c8170720444a89507e041d9,0x43c8790f23a43c8790f21e09c8791961e4108790fa1dc3c8790f21e43c8790f61e43d8790f61e43d88d0f21e43c8791921e43d8790f61e43d8770f21e43e87b00e1e43e8790f61e43d88d0ee1dc3d8610da1ac5284d14a05c5281114a2ac5281705204318,0x43c13b0f232c3c8790fa1e4758790f21e43c87b0f22c43c8790f632c2d8790f61e4658790fe1e43e8790f61e43c8790f61e43c8791621ec308790f21e43c8b10f21e43c88d11a2c43c87b0da1ac528df14a1345281714a044528170ca042ec,0x21e09e8791961e43c87d0f23ac3c8790f21e43d8791621e43c8cb0f21ec3c87b19615c3c87f1621cc3c87b0f21e43c87b0f21e43f8c911a1843c8790f21e43c8b10f21e43c88d11a2c43c87b0da1ac528ab14a1345281714a044528170ca042f7,0x43c8cb19616c3c8cb0f232c6585b0f232c3c8cb1944fc3c8cb0f232c3e85b0f232c3c8790f232c3c8790f21e46587916232c3e8790f21e43c8790f22343c8790f21e43c8b111a1e43c88d11a2c43c87518e1b46386b19213464817192044108170ea04318,0x11622c4588731622c4588770e62c4588cb0fa2c4588b11621dc588d1162344638b10f61cc028b11623443b8d1162344398b10f61dc3b8d1162344638b10ce1cc028d10ee1cc688730ee1ec398051863b42684d18605c6181102e05c398110e604302,0x8cb19632c2d8cb19632c398cb19632c658cb0fa1ec038c70f632c658c90fa1cc3387d0fa31c338730405042986b09a1342a8170aa04404817022041d9,0x8cb19632c6587d0b632c398cb19632c2d8cb1961f4758c71d632c658c90fa1cc3387d0fa31c338731d04dc298ed1b61342a8170aa0440b817022041d9] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2_72 : SafeN bank2 72 12 := OneRow.joinRows (book := book) (width := 11) safe3 72 [0x10f232c658791961e43c8790f232c3c8b10f21e43c8791961e43c87911a31c3c8791961e4658791961e4658790fa1e43d88d18e1e0a18790f21e43c8b10f21e43c88d11a2c43c87b18e1ac6484d1921346481719204452817022042d6,0x110620c1087d0fc5344187f104528a48830f61ec3f8830fe20c1189828e1fc3d87b0f60843d87f0fe1d41182228a08c1983307e05c2484f07c24c1f8ee06a249fa,0x111622c3b88710e24445887116218a788b10621c1188b1061dc4388711621c458870461ec438230f451c4588310e1dc3b88b0ee0843b87b10e08c3b87b10e21c4387510e08c4387510e08c4382b0462244382b10e08c438230660cc1481704a13c140950523bc140030500f35a,0x43c8790f05443c8830f21e43e87911e1e43c8790ee0843c8790fa1f43c87d0f21ec3c8790f21e44087b0f21e43d87f01e1e43d8790fa1e43d8770561e43d8790f21e43d8790ee1e43c87911a1dc3b8770660cc328170ca124328490c825c3281304a05318,0x15b0ce198ac8750ce1d4101570ea1cc3a8670c2184308210c0554318610ce19c398202a61cc338210421cc3382028e0141986b1be33c1c8170720440b81707e04205,0x4408770ec5744387710e1dc108870ea1dc108871961dc4387710220443877042204308770fa2043d82100e204408770ee1dc398770421dc398770fa084038770ee1dc108770421dc3e8770421dc3b8770e61dc3d82028e1dc3d87b0661ac6f8cf04a05c1281104a05c1281705204370,0x8790ea1e4658782be1e43c8eb0f21e43c8790f61e4588790f232c3c87b0f21ec658570f21fc3c87b0fa16c3c87b1621ec638790f21ec3c8790f21e43d8b10f61e43d8790f21e43c8b10f21e43c88d11a2c43c87b1e63c43289714a37c5289714a044528970ca04339,0x43c8831061e44187d01e1e4418791061fc078791061e44187e2c21e44188b1060ac078791061e4418791061e43c8791061e43c87911620c3c8790f21e43c8790f222c418790f21e43c8791161e43c87911a22c4588b0ea0cc3a8330ea05c3384f0ea1143a8f504605344,0x111a1fc468cb11a2344687511a234468870ea2344688d11a2344688d10e1d44688d10632c4688d11a2344388d1621d44687b0ea2644688d16221c5887511a1fc438871621d44687f0ea2645887510e08c3a8990e60cc3981709213c390990e60482b8190ea0432e,0x111a1d4468cb11a2344687511a234468b10ea2344188d1962343d88d0ce2343a88d1962343a8870ea080ab88d0ea2344688d11a21c4682316219c4682111a234588871621d44687f10e21c5887511a1fc5887510e08c3a1650e60cc2484f0e42743981105058b2e,0x111a1d4468cb11a2344688d10e1d4468b10ea2344188d1962347588d0ce2343a88d1962343a8870e8570ac88d0ea2344687511a2344388d16219c4688f11a234588871621d44687f10e21c5887511a1fc5887510e2443a14d0e60cc7b84f0e459c398100b20632e,0x88d0f22344688d11a2343c87911a1e0af88d0f232c468790ea2343c87911a2344015b0f2234468b10ce1e44688d11a2344388d11a2c43a8791185ac4687911a1e44687711a084588331621245816916027c5881114e062b5] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2_84 : SafeN bank2 84 12 := OneRow.joinRows (book := book) (width := 11) safe3 84 [0x43c8cb0f232c3c8cb19616c3c8cb0f232c3c8cb0f232c3e85b0f232c588cb0e61e43c8791961e43c8790f232c3c8b11961e4658790f21e43c8790f22343c8790f21e43c8b111a1e43c88d11a2c43c87518e1346386d1921346484d192044568a10ea04318,0x111a2344687511a234468870ea2345887d11a20c468cb11a1ec4686711a1ec468cb11a1d44387504055c4687b11a20c6588d11a2344688711a2c44688d11a2c4438b111a21c438b111a2c4438750e60cc398171be33c398170e6044148170ea04302,0x87b0fa1f43f87d0fe1f0b687f0ce1d43d87b0f61fc3d87b0c21ec3e87d0fa1f43987b00a1f40387d0c21f41986a1da144048450120c40402900a0c9d9,0x10f61f43387d0f61d0b816f0fa1cc3a87b0f61ec3d87b0f61843d87b0f61ec3d87b0f6184338730f6014198fc1e23ec1c8450723e02d00d00a0c9ce,0x88d0c22344688d11a2344617311a344588b10ce2346588d11a1844688d11a234308b119631c4688d11a2346888d0c22c46388d0f61840288d11a2c4588b10c2234658d111a184588c711a1f4308070661ac320f30ca114328310c803c318110c20cb0d,0x21e4658791961e43c8cb0f21e43c8790f232c3c88d11a1e4658791961e4658cb0ae1e4658b10e61e4658790f21e4658790f232c6488d0c21e43c8790f21e4588790f61e43c88d0f22343c87b1921ac6417519235c648451920c45205f066042f7,0x111a1d46585b11a32c4686711a32c4687519615c468cb10e1d43e85b11a32c4688d11a2344688d10e1d4468b10ea19c4688d11a2344388d1622344688d16221c5888d0ea21c438b111a2c4438750e60cc398ec1ea144398450e60c0300130ea04302,0x44688d11a2344688d11a19c468b10ea19c4688d11a2344688d1a22345886711a32c3385b11a2344688d1a22c4398b118e2343e86700e234468d111a2c43388d0fa19c038b111a19c5886711a1f4338070c21ac5d8510c2114308310c0054398330ce0cb18,0x4658cb19632c658cb0ce1d4658cb19632c3e8ca3005cc658cb1963243e17f0e6198b787d0fa1cc3e8662f85ec2a86a1f21442a8450aa0c0bc177066041e4,0x10f21e43c8790f21e43c8cb196234438790f21e43c8790fa1e4658790fa1e46587d00e2343c8790f21e4648790fa1e4648790fa1f4038770f05c43c87d0f21f43c87d0f21f44687911a19c3c87d11a19c3b1850f61a87d8510f61143d8310f41943d1830660432e,0x8791961e46587919632c2b8791961e46587d0b61e4658b10c61e46587919632c3c8790f21e43c8cb0f2234468790f232c3c8790f21e46588d0f232c3c8790f21e4588790fa1e43c88d0f22343c87d1920cc648f11903f4648451920c43d01b0660430d,0x110620c3e87f0fe03c4187f1060ac078070fa08c3f8830fe20c111871061fc3e87d0fa0841087f0fe1d41582b1120ac02833066400800b700a114028ff006269fa] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2_96 : SafeN bank2 96 12 := OneRow.joinRows (book := book) (width := 11) safe3 96 [0x220c4187d0fe1fc078070fe20c1580f1061f41187f1061fc4118a31220c3e87d0fa1f4158210fe1fc3a82b0560ac028330661b0820bb00a114029020cc079ef,0x88d11a2343388d1962343388d11a2343b86711a2343f8cb11a19c4688d11a2344688031a2345887511a1ec4688d0ce2344687711a0844688d1621dc5887511a1fc3380f0ee1dc5886711a1fc588750ee0ac3380f0c60cc0884d0c4394318450c6044128190ce04339,0x21e44688d118644468791961e446879196234468eb0f21e43c88d0f21ec3c88d11a2344688d0f22344688d11a19c4688d1621d43c88d0f6234468b111a2c41087911a1e44682111a1e44687711a0845886d16063c58107162114588331001aaf7,0x10f220c418791061e4418790f21e4418790f21e4458830f21e44187d01e1e4418790fe1e4418791061fc0787910622c418231321e4418790f21e43c8790f222c418790f21e43c8791161e43c87911a22c4588b0ea0cc3a8110ea0442484f0ea1143a8120da0632e,0x44687511a1d44688d11a1d44688d11a21c3a88d11a20c3a88d11a2344688d11a21c3a88d11a2344688d10e2345887511a1f43a89911a234588871621d44687f0ea03c438871621d44687f0ea03c5887510e0ac3a80f0e60cc3986d0c42f4398450e63d4148150ea04344,0x111a1fc4687511868c468cb11a1d4331a111a1d44686711a1fc438750f867c4687511a2344688d11a2345887511a20c4688d11a2344388c33a2c0c688d0f6234468b110c66c5887511a1fc3a18910e21c5887511a1fc5887510c6643a1970e60c8850c10e61143983232864b5a,0x10f221c3c87910e1d8d48790f21e4438790fa2343c87f10e1e43e88d10e1d44688d10e22c4388d10e2344382b1022045888716221c4382b10e21c4318b10e21c4388710e21c438b10ea21c4382310e2c43a88710c69c3b83221830c3b8450ee0cc3b0710ec6932e,0x88d11a1d4468791961e44688d0f06ac3c88d11a4143c8790f22343c87d0f22344688d11a19c4688d10e1d44688d16219c3c88d1062344688d11a1e44688d11a1e44687b11a1e44682311a1e44688711a08c588331623cc5810f162114588330ec09b0d,0x10c21f43e87f0fa1fc3e19f0fe19c3a87d0f61ec3f87d0f601c3187b0fa1f43e87d0e619c0287d0fa1843e82100e01c1986a222144048450120c40400b00a041fa,0x10c2414338750ce1d0d41a10ea1cc3a8670c2014308610423ac318610ce19c398210ce01c028210421cc33873042014198ed1b431c1c8450720c83902b00a041fa,0x10f21e0d58790f61e4658790f21e43c8783461e45888d0f21e43c87b0f21e43c88d0c2234418791961e43d8790fa1e4658790fa1e43d88d10632c3c8790f21e4588790f61e43c88d11a2c43c87b0661ac521131483ac5284514a0c45202d0c204302,0x4468cb11a32c468750ce014468cb11a32c468cb10e1d43e85b11a32c588750ce2344688d11a234468870ea2345887511a1d44688d11a2344388d1622344688d16221c5888d0ea21c438b111a2c4438750e60cc3986d0c4324398450e60c83a02f0ea04318] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2_108 : SafeN bank2 108 12 := OneRow.joinRows (book := book) (width := 11) safe3 108 [0x10f21e43c8790f21e43c87f0f22343388d1061e43d8791961e4658790fe1e43e8790fe1e43f87c33e1e43f88d1061d43c8790f21e43c8791621e43c8790f21e45888d0ea1e43c8b10f22343c87f0fa0cc3e83222a1443e8450fa0c43e0310ea04302,0x44688d11a2343388d1222344688d0ee084468b10c22344188d11a1844688d11a2344086111a2c43088d1062344688d0c22343b8610fa2344687b0fa234468770ee2c43a88d0f61dc3b8b10ce2343d8611121dc1086031c5d42f8ab0be28c2f0a10be04c128150ca04344,0x43c8790f21e43c9070f21e43c8790f21e43c8790f21f43c8790f21e43c88b1061e43c8791186444613d1186b44611b11828c460810ec1e1b8,0x8831046f43e87e37620c3f8823706dc4187b0f61fc4187f10608c4c1b50fe1ec3d87a3646c43d87f0fe1d423823046088c917707e05c6a8d507e0641f81235e04205,0x88b1162043b88639222c4388b10e08c4588310c71c458831022044388b10e22c438230401ec4388110222c438231021ec111c510070c3d1c11161ec4388710e1fc438230446fc4387504611c4382310e08c4382310e08c438223285e41481623c34c1481f05204b39,0x11a23443b8871147346888b1a222c4f8d10ee1dc458d1116344458770ee3444587713e22c4588b116278cd17f044548910d904472c110830446f9ce,0x10f21e43c8790f07443c8790f222c4f8790f21e43c8790f21e43c8790f21f43c8790f222c4589f116228ce1810c0554301cf0c029430085044711ce,0x21e43c8790f21e4418790f21e43c8790f21e43c8790f21e43c8791161e44f8790f22344589f11622c3a19f0e8558930dd0e82a43a087044749c3,0x8790f21e43c8790f222c418790f21e43c8791061e43c8790f220c3c8791161e0e88790f2234451d711622c3a1a10e8564700df0e87543a0883906e9d9,0x43c8790f21e43c8790f21e4418790f21e43c8790f222c3c87711868c4615b1184a4461d91182ac4608b1006f160,0x111622c4087710c7744588711621c1188b106218ed88b1062044088711621c4588704622c4187b10e08c30887102204458870462043d8810421ec0388b0f621c438870fe21c118870ea08c2388705621c1188704621c1588704621c3a87434860c148162543841481f05204c1481905204386,0x11161e4458791161e43c88b1161e4458791164244688b11a22c4590911622c4588b10c6a44315d1c438c431df10c2344307d10c771a2] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2_120 : SafeN bank2 120 7 := OneRow.joinRows (book := book) (width := 11) safe3 120 [0x111a234461e111a2347088d11a2343b82111a2c43a88d0fe234338cb11a2344688d11a2043088d11a1fc6588d11a1844688d0ee2343088d0f61844688d1621dc5887511a1fc3b87716219c4687f0c2264588750ee08c308990660cc2f8970be13c2f0af0be04c128150ca0435a,0x21e43c8790f21e43f8790f21e43c8791186ac461e111857c461e31182c44608f10c0f913,0x110620c3e87f0fe03c4187f1060ac078070fa08c3f8830fe20c111e51061fc3e87d0fa0840389f0fe1fc3a82b0560ac0200a2c6058960e700a07c02813006041fa,0x11662cc338750ea2cc158411662dc208350ce3843a8b23bc754598b716619c3382b1221cc868b30560ac5b8750561d41a8442ce05c8584f06a04c0f81500a041fa,0x22344688d11a1d46588d0ce2344688d0ee19c468b10ce1ec4688c3c62344688d11a200ec88d16079c4688311a2344686711a1dc468b10ce1cc4688d1621dc5887511a1f43b87716219c4687d1620ac3b8210c43a8b484d0c42d4318450c4244120410c204323,0x88d0ea1fc4688d11a2343a88d11a2344387511a2344187f11a2344688d11a2344387511a2344187511a2344688d10e2345886711a1f44688d16221c5887511a1fc3a80f10e21c5887511a1fc5887510e0ac3a80f0e60cc3984d0c613c398450e60403f8190ea04339,0x2234468cb0ea2344688d0ea2344688d10e1d4468b10ea1f44688d11a2344688d10e1d4468b10ea31c4688d11a2344388d16219c4687b11a234588871621d44687f10e21c5887511a1fc5887510e08c3a1e90e60cc3981625c3a4390b30e60cc140430ea04323] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
theorem safe2 : ∀ i t, bank2 i = some t → ¬Possible full target t := pageAfter (appendSafe (appendSafe (appendSafe (appendSafe c2_0 c2_12) (appendSafe c2_24 c2_36)) (appendSafe (appendSafe c2_48 c2_60) (appendSafe c2_72 c2_84))) (appendSafe (appendSafe c2_96 c2_108) c2_120))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1_0 : SafeN bank1 0 12 := OneRow.joinRows (book := book) (width := 11) safe2 0 [0x580a01300e0180880f00e03c0100f01e0200680d0160340500a01202c038090120200381b00e01c028030060080200303205c0a81500205400812002041ef,0x82605a094108200560ac1082b04200c1580f04200c1580f04a0a41482705209c1402904e02c1402704e02c1082504a08c108030480941202304606c1082104201c108030420141080304200c1080304200c108020400780e8160340640e81f03a04b0d,0xf81e03b00a0101c8410040dc208350820d81a83f0740c81883b07a0ec028370040bc1c83706a00c1a80500600c198310220440982f05a04c09813002041ef,0x1482804f00a0142080209a1041a04b0820d82483f0741182283b07a0ec1b83700410c1c84700600c1a8050060142284408205c2284305a04c0f815002041ef,0x198328560c616c2b85b0101842d8380be1642c8590b01702d8580b20fc2b8570aa024298370120241c80906c1582a85109e134258430960b80c815092041ef,0x1fc338600fa19c028610d219c308670481ec3386306e1983c86106e1903b8650ca184320740e61942f0710ce034308570c20dc308370c2024128090c81bc308610c6094318050c2024128250c60dc308090be00c1206c0d41a42484d0ba1142e81203605323,0x2442b85611e16c2b85b0102342d08a11215c2c8590b20204386e10a15c2b8550120e41b8090121bc1b8381042043686b09a134258170960440b817022041ef,0x43a0ab0e82a0538610cc2943a8670ea0a0518750e42843a09f0ca1643209d0ce0dc3a83f0ce1643a83f0520f84d0990ea0fc338650ca194148650be0dc320970ce19c398290e60fc3380d0520a43983f0ce0343983f0502541f0930660cc2484f0e01043881003a06344,0x21605e8570b615c2d0ba1721685b0b50ae1642c8590102c8588590ae15c2a8090720d8578090120e4048370102b41986a0d2144258450960c00f003066041ef,0x8741b21d06b8601aa19c2b86700a0d86987500a19c1b87500e084028081a21d40386019e19c3a8670e8330658750e43243a0c70ce18430861040314310c30c2024338670e6084398050ce01c020c1042084398050ce01c3980504200c020bf0661b0350550721141c83204001365,0x21e43c8781ba1e4418790f21f43c8850f21e43c8770421e43c87b0f220c3c8790f61e43c8790f22043d8790f21fc3c87b0f21ec3e8070f21ec3c8790f21ec3c8770f619c3c8790ee1dc3b8761882cc320870c836c3206f0c810c3202f048092f7,0x4418821d61f43f0e91061fc418221ce20c3d87b0fe20c3f8830fe1ec3d87b0461e87287f0fe1d4110e3046088650b907c2603905b07c1141f0301c0379e4] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1_12 : SafeN bank1 12 7 := OneRow.joinRows (book := book) (width := 11) safe2 12 [0x111622c4087710c3bc4588711621c1188b10621c1188b1062044088711621c4588b1061ec4388110222c438231021ec4382b1021ec1188910e21c4387510e08c4387510e0ac1188910e08c4382310e0ac438221982ec1409a0e8174140470500cc140290503b32e,0x8791061e43f8790f21e0798790f223c3c8790f221c118790f21fc3c8830f21ec3e8070f220c4387b05603c3c8830f21fc3f8790f21e43c8810f61e43c8790f61e43c8870f21ec3c87911a21c4388619c2f4320f10c8274320770c8124320350500330d,0x8831061f43f87f01e20c3f8830fa08c3f8830fe20c110e71061fc3e87d0fa0ac108890fe1fc3a82b0560ac020d01442303d061008134020370043d1d9,0x8831061f43f87f1060ac078830fa23c3f8830fe208770e91061fc3e80f0fa1f4158850fe1fc3a82b0560ac020d214823c340630083dc02038054041d9,0x10f21e43c87f1061e43e8790f21e43b87d0f21e43c0f30f21f43c8830f21e43c8791003ac3c8790f21e43e8790ee1e43c87f0f21f43c87d0f21f43b82b0f20843c87911a1dc3b8770c0350530910c01f4300f90c013c3003b04804ad6,0x43c87d0f21fc3c8830fe03c3c8830f21fc3c88311620c1580f0f220c3c8831061e43c8791061e43c87911620c3c8790f21e43c8790f222c418790f21e43c8791161e43c87911a22c4588b0e83ec3a0d70e82a4330650e81443a03c058052ec,0x10f220c418790f21e4418790f21e4458830f21e43c8790f21e43c88b1061e43c87d0f21ec3c87f0f220c3c87f0f220c4588304439c3c8830f21e43c8791161e43c87911a22c4588b0e83643a0ab0e83f03f0670e814c3a03f04c05ad6] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
theorem safe1 : ∀ i t, bank1 i = some t → ¬Possible full target t := pageAfter (appendSafe c1_0 c1_12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_0 : SafeN bank0 0 1 := OneRow.joinRows (book := book) (width := 11) safe1 0 [0x901102100e0180f80f00e03c0101d01e0200d80d0160340501802e02c038090120240101500e01c028030060080901001c0300500900001c00004004001ef] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
theorem safe0 : ∀ i t, bank0 i = some t → ¬Possible full target t := pageAfter c0_0
theorem exclude : ¬Possible full target (MorningSuffix.rootState 9 3) := safe0 0 _ (by decide +kernel)
end B9
namespace B10
def book : Codebook := ⟨[], #[0x3aeeb2c,0x3860828,0x3df3840,0x31c2090,0x31c3860,0x3df3860,0x2a28040,0x3df38c0,0x1cb,0x1c7,0x383,0x38c3144,0x343,0x1c3,0x18b,0x193,0x1d3,0x1a7,0x14b,0x313,0x30b,0x24b,0x293,0x28b,0xcb,0x3964928,0x183,0xc7,0x303,0x143,0x1a3,0x187,0x243,0x283,0x127,0xc3,0x67,0xe3,0x35f3860,0x207,0x309,0x107,0x10b,0x87,0x18d,0x223,0x35d3860,0xa7,0x2b2c140,0x4b,0x47,0x27,0x147,0x3dbaa28,0x2a28240,0x57,0xe7,0x8b,0x319,0x10d,0x2a28840,0x20b,0x20d,0x3db2828,0x23cf140,0xd7,0x311,0x203,0x403,0x103,0x321,0x113,0x83,0x43,0x3aeea28,0x213,0x291,0x3aceb2c,0xa3,0x12b,0x3aca228,0x3aeeb28,0x38c3140,0x3ace32c,0x93,0x123,0x191,0x38c2040,0x39f3840,0x6b,0x8f,0x199,0xb,0x13,0x189,0x153,0x53,0x2b,0xeb,0x219,0xd3,0x14d,0x8d,0x119,0x3acb144,0x17,0x7,0x3140228,0x23,0x63,0x39f38c0,0x35f3840,0x35f38c0,0xcd,0x3acf144,0x211,0x3144828,0x149,0x3df3844,0xc9,0x3160828,0x2328040,0xf,0x2bcf140,0x3550828,0x35d3840,0x35d38c0,0x960828,0x348228,0x550490,0x35961c0,0x115,0x38c2090,0x39f3860,0x2b2c144,0x1c1,0x111,0x421,0x3df3828,0x3db692c,0x3590228,0x2828040,0xcf,0x117,0x3140828,0x2228040,0x97,0x3560828,0x11b,0x3a6aa28,0x2860828,0x31c2040,0x2248228,0x23cf1c0,0x3592040,0x33,0x3acab2c,0x3aca22c,0x221,0x91,0x151,0xd1,0x129,0x3acea28,0x3ace328,0x131,0x73,0xb3,0xab,0x35baa28,0x3592028,0xe1,0x3596128,0x31f3860,0x109,0x3144128,0x69,0x2a28090,0xa9,0x1b,0x3142090,0x4d,0x2ac3144,0x2ac2090,0x2bcf144,0x181,0x31c3828,0x2bcf1c0,0x3acf140,0x3acb140,0x2a28844,0x38c2044,0x39baa28,0x3144228,0x31f38c0,0x31d3860,0x35f3844,0x28c3144,0x28c2090,0x35b2860,0x3db2840,0x3db28c0,0x3aca2cc,0x89,0x3593860,0x3db38c0,0x3db2860,0xd9,0x59,0x99,0x1a1,0x51,0x9d,0x4f,0x3140028,0x121,0x95,0x49,0x25,0x55,0x1d,0x3dbaac0,0x39b2828,0x39f3850,0xb1,0x2a28044,0x38cf140,0x31b2860,0x39b2840,0x39b28c0,0x31d38c0,0x3193860,0x39b3860,0x39b38c0,0x29,0x35b3860,0x35b38c0,0xa1,0x2328090,0x19,0x15,0x2ac3140,0x45,0x31,0x85,0xd,0x35,0x3192860,0x39,0x61]⟩
def dict : Array Nat := #[0xff00ff00,0x50005ffffffff,0x5000fffffffff,0xf0000ffff0000,0xf000f0f0f0f0f,0xf000fffffffff,0xfffff0f0fffff,0x330033ffffffff,0x550000ffff0000,0x550000ffffff00,0x55005555555555,0x550055ffffffff,0x5500ff5555ffff,0x5500ffffffffff,0x555555ffffffff,0x55ffff5555ffff,0x55ffffffffffff,0xff0000ffff0000,0xff0000ffffcc00,0xff0000ffffff00,0xff00ff0fff0fff,0xff00ff55ff55ff,0xff00ff55ffffff,0xff00ffffffffff,0xffffffffffffff,0x500050005000500,0x5000f0005000f00,0x5000f005500ff00,0x5000f00ff00ff00,0x505000005050000,0x505000055550000,0x5050000ffff0000,0x505050505050505,0x505050555555555,0x5050505ffffffff,0x5050f0f00000000,0x5050f0f05050f0f,0x5050f0f5555ffff,0x5050f0fffffffff,0x505ffff00000000,0x505ffff0505ffff,0x505ffff5555ffff,0xf000f0000000000,0xf000f000f000f00,0xf000f00ff00ff00,0xf0a0f00ffaaff00,0xf0a0f0a0f0a0f0a,0xf0f000000000000,0xf0f00000f0f0000,0xf0f0000ffff0000,0xf0f0f0f00000000,0xf0f0f0f0f0f0f0f,0xf0f0f0fffffffff,0xf0fffff00000000,0xf0fffff0f0fffff,0x1111111111111111,0x11111111ffffffff,0x1111333311113333,0x111133335555ffff,0x11113333ffffffff,0x1111ffff00000000,0x1111ffff1111ffff,0x115533ff115533ff,0x4400cc004400cc00,0x5050f0f000000000,0x5050f0f05050f0f0,0x5050f0f0f0f0f0f0,0x5055f0ffffffffff,0x5500000055000000,0x55000000ff000000,0x5500550000000000,0x5500550055005500,0x550055005500ff00,0x55005500ff00ff00,0x5500ff0000000000,0x5500ff005500ff00,0x5500ff00ff00ff00,0x5500ffaa5500ffaa,0x5500ffff00000000,0x5500ffff0000ffff,0x5550555055505550,0x5550fff000000000,0x5550fff05500ff00,0x5550fff05550fff0,0x5555000000000000,0x5555000055550000,0x55550000ffff0000,0x55554400ffffcc00,0x5555505055555050,0x5555550055555500,0x55555500ffffff00,0x5555555500000000,0x5555555555550000,0x5555555555555555,0x555555555555ffff,0x55555555ffff0000,0x55555555ffffffff,0x5555777755557777,0x55557777ffffffff,0x5555ff005555ff00,0x5555ffff00000000,0x5555ffff4400cc00,0x5555ffff5050f0f0,0x5555ffff5500ff00,0x5555ffff55550000,0x5555ffff5555ffff,0x5555ffff7777ffff,0x5555ffffffffffff,0x55ff000055ff0000,0x55ff55ff00000000,0x55ff55ff55ff55ff,0x55ffffff00000000,0x55ffffff55ffffff,0x8888000088880000,0x8888888888888888,0x8c880c00cc88cc00,0xaa000000aa000000,0xaa00aa00aa00aa00,0xaaaa000000000000,0xaaaa000088880000,0xaaaa0000aaaa0000,0xaaaa888800000000,0xaaaa888888888888,0xaaaa8888aaaa8888,0xaaaaaa00aaaaaa00,0xaaaaaaaa00000000,0xaaaaaaaa88888888,0xaaaaaaaaaaaa0000,0xaaaf000fffffffff,0xaaff0000ffff0000,0xaaff00ffffffffff,0xaaffaaffffffffff,0xafaa0000afaa0000,0xafaa0f0000000000,0xafaa0f00afaa0f00,0xafaa0f00ffaaff00,0xafaaafaa00000000,0xafaaafaaafaaafaa,0xcc00cc00cc00cc00,0xcc88cc00cc00cc00,0xcc88cc00cc88cc00,0xcc88cc88cc00cc00,0xcc88cc88cc88cc88,0xccc8ccc0cc00cc00,0xcccc0000cccc0000,0xcccccc00cc00cc00,0xcccccc00cccccc00,0xcccccccc00000000,0xcccccccc4400cc00,0xcccccccccc00cc00,0xdd55ffffcc00cc00,0xdddd0000dddd0000,0xddddccccddddcccc,0xddddccccffffcccc,0xdddddddd00000000,0xddddddddcccccccc,0xddddddddddddcccc,0xdddddddddddddddd,0xddddffff00000000,0xddddffffcccccccc,0xddddffffddddffff,0xeeaacc00eeaacc00,0xeeee0000eeee0000,0xeeeecccc00000000,0xeeeeccccaaaa0000,0xeeeecccceeeecccc,0xeeeeeeee00000000,0xeeeeeeeeeeeeeeee,0xf0f00000f0f00000,0xf0f0f0f000000000,0xf0f0f0f0a0a00000,0xf0f0f0f0f0f00000,0xf0ff0000ffff0000,0xf0fff0f0fffff0f0,0xf0fff0ffffffffff,0xf5f0fff000000000,0xf5f0fff0f5f0fff0,0xf8f8f0f000000000,0xf8f8f0f088880000,0xf8f8f0f0f8f8f0f0,0xfaf0f0f000000000,0xfaf0f0f0aa000000,0xfaf0f0f0faf0f0f0,0xfafa0000aaaa0000,0xfafa0000fafa0000,0xfafaf0f000000000,0xfafaf0f0aaaa0000,0xfafaf0f0f0f0f0f0,0xfafaf0f0fafa0000,0xfafaf0f0fafaf0f0,0xfafafafa00000000,0xfafafafaaaaaaaaa,0xfafafafafafafafa,0xff00000000000000,0xff000000ff000000,0xff00ff0000000000,0xff00ff00aa000000,0xff00ff00aa00aa00,0xff00ff00f000f000,0xff55ffffff00ff00,0xffaa000000000000,0xffaa0000aaaa0000,0xffaa0000ff000000,0xffaa0000ffaa0000,0xffaaaaaa00000000,0xffaaaaaaff000000,0xffaaaaaaffaaaaaa,0xffaaff0000000000,0xffaaff00aaaa0000,0xffaaff00ff00ff00,0xffaaff00ffaaff00,0xffaaffaa00000000,0xffaaffaaaaaaaaaa,0xffaaffaaff00ff00,0xffaaffaaffaaff00,0xffaaffaaffaaffaa,0xffccffcc00000000,0xffccffccffccffcc,0xfff00000f0f00000,0xfff00000fff00000,0xfff0fff000000000,0xfff0fff0f0f0f0f0,0xfff0fff0ff00ff00,0xfff0fff0fff0fff0,0xfffafff000000000,0xfffafff0ff00ff00,0xfffafff0ffaaff00,0xfffafff0fffafff0,0xfffafffa00000000,0xfffafffafffafffa,0xffff000000000000,0xffff0000aaaa0000,0xffff0000cccc0000,0xffff0000f0f00000,0xffff0000ffffff00,0xffff5500ffff5500,0xffff5500ffffff00,0xffff5555ffff5555,0xffff5555ffffffff,0xffffaaaa00000000,0xffffaaaaaaaaaaaa,0xffffaaaaffff0000,0xffffaaaaffffaaaa,0xffffcc00cc00cc00,0xffffcc00ffffcc00,0xffffcccc00000000,0xffffcccccccccccc,0xffffccccffff0000,0xffffccccffffcccc,0xfffff0f000000000,0xfffff0f0f0f0f0f0,0xfffff0f0ffff0000,0xfffff0f0fffff0f0,0xffffff0000000000,0xffffff00ff00ff00,0xffffff00ffff0000,0xffffff00ffffff00,0xfffffff0ffff0000,0xffffffff4400cc00,0xffffffff5500ff00,0xffffffff55550000,0xffffffffaaaa0000,0xffffffffaaaaaaaa,0xffffffffcc00cc00,0xffffffffcccc0000,0xffffffffcccccccc,0xfffffffff0f0f0f0,0xfffffffffafaf0f0,0xffffffffff00ff00,0xffffffffffff0000]
def bank0 := pageBank dict 12 1 9 #[0x1fa]
def bank1 := pageBank dict 11 31 18 #[0x7efe923fa7cfe8f3fa3cfc9e7fa707e917fa6d7e8edfa6c7e983fa39fe951fa1a7e4bdf9,0x1cffa877e989fa86fe955fa5576a17fa4a7ea15fa3f7e8fdf283fe987fa80fe953fa]
def bank2 := pageBank dict 10 238 27 #[0x7e97bf2912f7e5f25efc9e4bdf93c97be2f32f7e4bc56fc800adf97717bf2e02f7e5165efcb60bdf92f123f200247e5825ef88013df9,0x6c0d3f200167e58234ecb9cbdf98717bf2c42f7e61a5efcaa8bdf95517bb30b2f7e5285efc9f8bdf100173f2c32f7e6025efcaa4bdf9,0x29ff40051fe95079f900071f9738d3f30e1a7e58834fcaa869d93f0d3e20019fe60234fcbf469d93c8d3f2791a7c40031fcb8069d9,0x6c22f750e60fe800bffd30555da002e7f4fd60f698279f9001cdfa00087f30e39fe95473ed3e4e7ea3c9cfe48b39faa1ca8fd2a951da,0x551dbb4793b7c8006ffcb9db1fa87363f4d86a7e800d4fd435b1ba6c2abb4d83f7c800ccfd405b1ba6c1e7f4d83cfc9b08ff50011fea,0x373f501706e9c079fd380f3f273a2ff4c445ee9548bed25117ea00423f48b3f7c800f5fd22cf3fa459e7e4006cfe9b479f9438edfa,0x809e7e4793afc9a679f934cf3b25f1e7e4be3cf48f272f9298f3f23c9abe200787e9e6aaed3ccfdf2799e6f4e7707e800ddfd380fdf2,0x29bf479357e4006afcb9cf3f2871e7e4c43cfca1a79f92a8f3f2551e7a50b3cfc92879f9428f3f23c9dfe4003bfca0c79f930cf3f2,0x551e7f4aa3cf6a1679fd250f3fa3f1e7e5073cfc80077fd418f3fa619e7f5013cfe9a679fd001a7fa699e7740069ee97c79ed0017dda,0x7eaabb4fd3f7c95491ed42923ea00427f4913f7c800f6fd3e589fa7caabb4f94a7a9f27ef9000f9fa001f3e50e3cfe98879fd434f3fa,0x33ff5017f7e800fefd405cffa87407f501627ea02c4dd40555da85407f5013f7ca0293f500127ea809f7e4a93f7c80037fc801f5fa,0x869fbe4aa3f748fc77f93c8fdf26b1fbe4d63f6c8fc61f8800c3f1003a3f400637e9cec3fd43587ba0030bf4c355769867efd30cfdf2,0x602abb4aa1af6400eafd0018ffa003e3f40074fe8007ff9438fdfa621fbf4aa3f76800d6fd001adba00187f2e73f7ca1c7ef9310fdf2,0x80313f4006f7e800d5fd31031f900063f2004b7aa1ae7fd43589ba003f3f4001afe5ceaaed43955da622abb50d55769f8aaed37d559a,0x1cec2fd3fdcffa003fff4007dfe800f7fd39ceff2003c7f50e5676800aced43901fa87203e50e73dea1ce77d39d89fa]
def bank3 := pageBank dict 9 558 36 #[0x8bf9003b091f90022c91b987304bdf1002fcbdf160aa8bdd1002e4bdf17eb04bdd100304adf1004393df9002a93dd90000137f90000131f9003e53de900278f3f10027917e9,0x350bdf900330bdf96c1e4bdf10000091f93c97891f1003b891f90039c91f90043891f90043491b9002a891d9001f891f1000008ff90040491b9003e491f9001e491f9001e491f1,0x1e4adf1001e4ad79001e4ad7100264ade90000133e9772a8bdd9001e4bdf1003b8ad7900374bdf900370bdf9701e4bdf100000a3f95522cbdd900420bdf9003d4bdf9459e4bdf1,0x831e4bdf1001e4b9f1619e4bdf1809e4bdf1699e4bdf1699e4bdb15f1e4bdd1002f8bdd100000adf9799e4bd713c978ad7100438adf9002a8add9001f8adf100000abf900414adf9,0xb3f955244bdd900424bdf9003d8bdf97caa8bdd97ca50bde9001f0bdf1551e4bdd9871e4bdf1621e4bdf1869e4bdf1551e4bdf1551e4bdd1859e4bdf14a1e4bdf1001dcbdf1,0x871f8bdf1621f8bdf1551f8bdd100438b9f9002a8b9d9001f8b9f1001f8b8f10000139e961aa8bdd9619f8bdf1003f8bdf980b10bdb90024cbde900000b5f9003e8bdf97eaa8bdd9,0x609e469d10039869d9872b0bdd9002b0bdd987200bdf100438bbf973b10bdf900258bde9003f0bdf973aa8bdd9872a8bdd9622a8bdd97e2a8bdd96faa8bd99602a8bdd1003e0bdf9,0x80b806999701e469d9701e469d10035069f9000005ff90039c59f9001f859f10000057f90040459b9003f459d9001e459f9001e459f10000115f98730469d9002fc69d90030467d9,0x3f467d9551e469d9001e467f9621e469f1551e469d1001dc69f1001e467f1699e469b15f1e469d1002a863d9001f863f10000061f973b8069d90037469d9701f869d10038067d9,0x459e4e7e20000073f9002a947da000007df9552a0f3d20029cf3f20043871f9002a871d9001e471f1003ec69d90037869d9003f069d9002a866d980b1069b9003e869d97e9f869d1,0x2fcf3f260aa8f3d200304d5f100001cbfa00001cafa0043843f9002a843d9003f443d9001e443f1000003df90000035f97caa8e7ca551e4e7d25522ce7ca00420e7ea003d4e7ea,0x6c2a8f3d200360eff26c2f8f3d26c1e4d5f1003511fea0023cf3e20035117ba6c2a9179a00421b1ba0000047f9003f183da003046bd9002e555da0000053f9003e983da003f57fda,0x35019f90000019f9003612daa0035155da0035154da00350fdf26c2a8fdd200360c3f10000193fa0033155da00330fdf200405a9ba0036127aa00350f3fa00360d5f900350f3f2,0x3d4f3725f22cf3d2459e4e5e200288f3f2459e4d5f10000011f900364f3f2551e4edd200438dff9002a8dfd900000ddf9001e4dff100000dbf90036019f900439a8fa00359a9ba,0x22cc3f1003d5cf7a003d589ba003d555da003d529ea003d4fdf25522cf3da00420f3fa003d4f37a0000145fa0022cd5f96222cf3b25522cf3d24a22cf3e200420f3f20022ceff2,0x284f3f1003ccc3f10039dbafa000000df900374fcf200380c3f100370fdf200405bbba00374f3fa00380d5f900374f3f200380eff2702f8f3d2701e4d5f100001e9fa0022c31b9,0x3c9a8cbf1001e4cbf1619e4d5f1809e4d5f13c9a8ad71699e4d5f1699e4d5b13c9a899f1001e499f13c9a899b1001e499b1002f8d5f15f1e4d5d1002f8d5d13c9a885d1001e485d1,0x551e4e5d2002d0f3d255298f3d200290f3f253250f3e2002f94dd2001e475f1871e4d5f1621e4d5f1869e4d5f1551e4d5f1551e4d5d1859e4d5f14a1e4d5f1001dcd5f1831e4d5f1,0x1e44bf1872f8f3d2622f8f3d286af8f3d25f2e8f3d2002e8f3d2862f8f3d25f250f3d2002f8efd2832f8f3d261af8f3d280af8f3d2722f8f3d269af8f3d269af8f3925f1e44bd1,0x69b10f3b269aa8f3d20034ceff200234f3e28734cf3b269b40f3b269aa8f3b269aa8f39285b4cf3b269a50f3b20034cefb28334cf3b269a34f3a2002e8f3f25f2a8f3d285af8f3d2,0x348efb2002f0efd2001dcd9f100000d9f100314f3f2002acf3d200308f3f20030ceff287404f37280b10f3b200404eff20024cf3e2551e4ebd2002dcf3d2001e4e3f100340f3f2,0x6faa8f3925daa8f3d2002ecf3d2551e46bd10031cf3f200294f3f200000f1f2621e4eff2551e4efd200348f3b2002f0f3d2001e4d9f100310eff200434eff2002a8efd200348eff2,0x143f900000eff2002b0f3d280310f37200378f3f200344f3f2621e431f1001e431f100258f3e286b10f3b2003f0f372002ecf3f2001e46bf1622a8f3d286aa8f3d27e2a8f352,0x2a8d5f9002a8d5d90042cd5f900250d5f9001f8d5f1001a8cbf900000cbf90030cd5f900404d5f9001e4d5f1001a899f90000099f9001a899b90000099b9001a885d90000085d9,0x2f8f3d20000149fa0029929ea0000075f9551e4d5d900418d5f9001e4cbf90034cd5f90034cd5b9001e499f9001e499b9002f8d5d9001e485d900438d5f900310d5f900434d5f9,0x2acf3da0024cf3ea00340f3fa00234f3ea00001a1fa69b40f3ba69aa8f39a69a34f3aa00439a7ba0034da1ba0034d559a0034cf3b20034d1baa002e8f3da004397dda0000175da,0x1e46bf9622a8f3da7e2a8f35a6faa8f39a602a8f3d2002ecf3da0000177da551e46bd9621f8f3f2551f8f3d200358f3b2001e4c3f100318f3f200310effa002a8efda00000d9f9,0x1f86ff1000006df9003f46bd9003f4c3f100244c3f1003e431f9003d954da003e4c3f100000c5f900000f5f2001f0c5f1002b0f3da00354f3f2001e431f900258f3ea003f0f37a,0x40589ba0040431f980b1031b90040431b9003f954da80b11559a80b10fdb280aa8fdd200404c3f1003f927ea80b1127aa0039d27ea0031127aa0024cfde280b10fbb2002a4c3f1,0x434c3f1002a8c3d100184b9f100184b8f100184aff1003bcc3f10018495f10018495b1000002df90000033f90030cc3f96b30cfdb200338fdf2619f8c3f10030cc3f1000019bfa,0x6b32cfdb200358efb26b238fda2871f8c3f1621f8c3f1551f8c3d1001dcc3f1003c8c3f1001f8aff100358c3f100358c3b1001f895f1001f895b10039cc3f100438c3f100310c3f1,0x95f90000095b9001f831f100258fde2622a8fcd2621f8eff2551f8efd2001f8d9f16b310fdb26b2a8fdd20032cfdf200358eff200238fde287358fdb26b350fdb26b2a8fd92,0x3f06bd9002a865d90037c6b99002a85b99003006bd9000002bf9001f831f9622a8fcda00001a9fa00439adba00359559a003591daa00438c3f900310c3f9002a8c3d900000aff9,0x40031f90031025f90039c31f90006025f90000025f90006003b9000015ff90000109f90039d2dea003112daa0043431b973b1154da002a831d9002e155da003f181da002a845d9,0x39c33f90039d25ea00000f7f200308eff2003fceff20039cd9f100439afba00438bff98735d01b287200bff100001b7fa000000bf90000195fa0000017f9]
def bank4 := pageBank dict 8 692 45 #[0x3f1825ee880172aa2f74400fa6097ba2007eafcbdd1000017e56f880000b92b5c4000055263b2007caa93dc900001f29bf4801549e3cf4400004d9e7e20000260f371002a93c8be480001084f7a400007aa7bd2004f22cf3e1,0x12648d4801f2aa24764010e3c923e200551e491d100000ee48f88020c79247c400003c91fe200699e491b1002f8f248e8800007e22fc400003c917e200001e491f1002a91648cc8000108246e400007a9237200459e491b1,0x15499e480000993f78400004c9e7c200551e4bdd100000f256b8801ba792f7c400003c947e2007aaa8bdd95522cf25ee880210792f7c400f53c97ae2006a1e4bdf1000012c48d4801ceaa2476400aa3f123a200001f88ff1,0x69aa8f25ec8b4d1a792f68400ba3c97ba200872f8bdd100001745ee8801547e2b744010e3c95ae200551e4add1000017c56e880154792b54401063c95ae200829e4ad710034cf256988017c792b54400993c95ac2000043933e9,0x258f25ef0801f8792f5c588aa3c97ba2fc551e4bd516faa8f25ec880176792f74400005d97ba200621dcbdf1002a8ee5ee880156792f74400aa3c973a20000270f3e10024cf25ef0801a0792f7c4008d3c97bc2d3681e4bdb1,0x2fcf234e8801827919f440000728d3b2000039468d900001005df8800010e4efa5cec455179b2005c2a8bdd1003f1805ee8b11547e2f344010e3f171e200551f8b8d1000021c9cf480000aa4e72400004e1fbc200561e4bdd1,0x1ba336c80202dd1a66400dd3c8d3b2006e9e469d100380ee34e8801c07919f4400007d0b3b2007e9f859d100000ee2cf8800007915fc400be3c8b3a2000021cf3f1000000089fc800000042fe40000451e7e200002fc66d9,0x3dfc80000791cfc400aa3c8e3a200003e866d9003f0f234ac801547919b6400de3c8d3a2007e1e46951002ecf234e8801547919b45a6aa3c8d32200699e467b1002e8f234e88017c7919f4400e76e8d1b2006e9f868d1,0xf223f880182791af4400005f9abe20060aa8d5d1000018265f88000000017e4000072809f2000000004f900001f821ec80000fa10f6400aa3c887a200001e435f1003d55473e52a9167939f0801083c9cfc400002a87dd9,0x35154796900000d8367c400d45f1e7a4006c2e8f3d200350f26af8801b07932fc400003c93be2006c1e499b1003617c6ae8801b07921744000047833d2000022c19b900351548b4d00000aa14f640000000a3f200003f447d9,0x1540cec801a8aa06364000055031b200001f819f100351547e6900000d430fc400d855187a2000000023f9000019861f88000101066e400006a24f5400001e419f900001a86afc80000d832fe400000013bf200001e419f1,0x22cf265f8801ea79355c4008b3c93362005f22cd5d1002851679f08000079047c400aa3c9bfa200001e4ddf100000f26db880000d4476a800006b03372000035109f1000021c0c7c800000004fe400000600772000021019f1,0x1166cf8801eac43ccc800f5551e6a4007aa50f36200001ea77b9001748b3cf4801085f1e7a4007aaf8f3525522cf272e100210793978800f53c9cac40055288f3d2000017ca2e900000791ffc5548b3c9aba200841e4d5f1,0x374f26af8801c07932fc400003c953e200701e499b1003817c6ae8800008b096e400007a8637200003d4c3f1003d55479ad00000001ffe400aa459abb20000420d5f9000011665fc80000a145fa4008b3c86362005da2cf3d2,0x17ca1e880000e7033e4000000013f200001f80cf100001ba617880000dc30fc400008081b7200001e40df900001ba6afc80000e032fe400003c81be20000374eef200001c06cf8801babe3cf4800e05d1e7a400701e44bd1,0x2f8d44ce88017c6a2664400793290ba2003c9a883d1001e4ac42a8800f24c2174400792610b2200002f8d5d100310f242e88021a792174400003b90ba200001e483d10034cf242e8801a6792164400aa509e7a2000027cf3f1,0x34d7c6ac88017c792674400be3c9332200872f8d5d1003117c6ae88021abe3574400be5d1aba200002e8d5d1004317c6ae88017c943574400be35197a200002f8cbd10030d7c6ae880202be3574400be3515aa200722f8d5d1,0x418f24cd8800f24c25ec401043c93362003c9308bb100404f24cd88016279266c40079261036200699e499b100001746af88017caa35744010b5f1aba200002f8cbf1002e8f26ae88020cbe3574400be3c997a20069af8d5d1,0x310f24cd88021a79266c400aa3c933a200001dc99f100418f24cf8800007925fc400c33c93362aa3c9a89991001e4ca4cd8800f256264c4010e3c9336200551e499b1002a8f24cc88021679266c400943c9336200001dc99b1,0x404f265f880126793578400003c993e2aa3c9a8ad51001e4ca56b8801a079357c400d33c997e200469e4d5e100000f24cf8b4da079356c5a6aa3c9ab2200699e4cbb169a34f26ad08000079266c4007932933e200871e499f1,0x2a8ee6ae880000bc3574400ab3c9aba200001e4cbf100310f265f88021a7932fc400aa3c997a200001dccbf100000ee6578800f26525fc400c83c997e2003c99483d100280f265f080000a03cf8400c33c997e30e809e4d571,0x2a8f23ae880000be1d74400ac3c9aba200001e4d3f100258f26af08000079347c400fc3c9aae200002ecd5f1622a8f26ae8bf1547935545beaa3c9ab22005daa8d5d1002ecf26ae880000bb3574400003c99fe200621dcd5f1,0x3417c79e9001a6ba3cf4800be469e784d3682f8f3920034d7479c934d7c8d3ce0800ba3c897a2005f1e449d100390f225e88017c790df440000599e7a400002c8f3d20000176a6e900000791e7c400005d29ba400002f949d2,0x3f17479a9001c4ba3cf4800e25d1e724005d1e44fd1000017ca5e900188be3bf4800005d1dfa400002f8d9d1000017679e900186ba3cf4a1d015f1e6a40080ae8f3d2002f92679e1001c2be3cf4800e15f1e5a400722e8f3d2,0x3411a79d134d548d3ce0800d3469df4400001e44ff1002f8f235e8801547912f4400003c893e200001e437f1000017a79e90017c790c74400be4b1e784007e2f8f352002f8f227e880188ba3cf4800c45d1e5a40086ae8f3d2,0xf270f88000079077c400d33c8636200682a8f2d200001a66cf8801888d3ce880000469dfc400699e41db10034cf235d8b4da0aa3ca49f8d3551e6240071aa8f3920034d7679c934d54791ae4400d3551df24000034cd9b1,0x1546ce8800006c32fc4000036195e200001b09bf100000d84dd8800006c21f4400003c85fe200001e433f100001866cf880202790c6c40000809b3e2006224cf3a2000012677f100000b63cf4800005a9e7a400551e4e3d1,0x311547769000008c3bf8800d2551df240069230efa2003117877e90018877367c400aa3b9b3a200001dcaf7100001a46cf880000d2366c400003b937e200001dc9bb100001786ce8800007721f440000621b3e20000434d9f1,0x2ecf235e880000790afc400003c8efe20000000d7f1001e4ee18f8b1154793bb4800005d9dfa400692a8f392000017479e90018879367c400aa3c9b3a200001e4af7100000f24df8800007926ec400003b863e20000258efe2,0x15e79f880000833cfc400c44b1e74400869e431b100000f226f880154790c74400df5d9e72400551e44dd1003117679e9001f8bb3cd4800e35d9e724005d9e44dd1003f0f235a880154791954400df3c8d72200551e45b91,0x1544ccc8000101266e400003290bb200001a883d9000009842cc800007e2174400000027ff20000000d9f100000f205f8800007906fc401003c862e200621e4257100000f212f8800f218095c400003c84ae2003c86003b1,0xfc65f8800007e32bc400003292ff20000320cbf900000ca41ec80000a032fa4000000283d2000030ccbf9000020265fc8000093357a400aa3c9aba2000019499f900001544cec801546a2666400003293372000043899b9,0x1a642cc80000ac357640000001a7f20000258d5e9000000068fc80000fc355e400c4551abb2007e2a8d5590037d546acc80180aa3574400000019ff200621f8d5f1002a8fc6ae880000c432fe4000086997f200002a8cbd9,0x3cfc80000bb357640000559abb20000000cbf900001a06afc80000d332fe40000469abd20069b40d5b90034d546acc80000d332ee400d3469ab5200551e4999900001a64cdc80000ba3576400005f197b200001e483d9,0x310f261f8801547930f4400003c92be200001e495b100000f216f880000770c7e400c4551ddb40000310d9f900001546cec8000079077e400000003bf200699e41db9003411a79d500000d3076e400d3551e72400003411baa,0x404fa18d8800007e1b3c400000018fe200001e417f100000f212bc80000843cfc400aa3c863b200551e445d1003f0f235ac80154791956400df3c8d73200551e45b9900300f235e8800fc790c7c588aa3f1e5a4006b2a8f392,0xffc80001010c6e4000000053f2000031029b9000020214dc80000180a6e400000005372000040425b9004055418cc802027e0c6c4010162187620080aa8c3d100000005bf880202930c6a400004986352000024cc3e1,0xc247f88000057257c4000076987e2008718495b1002a8c24ac8800c24a23ec400002b92b6200309288db1003b4c24ad88000000097e400d6619876200619f895b1000019c61f8800007e237c400c33092b6200001848df1,0x438fc4ad8801547e25644007e2511f6200001dc95b1001f89446d8801da7e256c4000030983e20000258c3e1003115461688021c612e3c400aa30971a20000270c3e1002a8c257e8800009a30f8400c43092b62005518495d1,0x310ee61f8801547730f4400aa3f15fa20000268fde1003598861d8801acaa30f44000065987e20000238c3e100439ac61d8801acd430ec400d65518722006b32cc3b1003591c61d0801887e256c400aa3f12ba200001dc95f1,0x310fc6cf8801547e3674400003f10fa2006b1f831b100001ac6cf8800008e3bf8800d63f03362d66a2a8fc92003595477c900000d6366c400d4471fb44d655238fd820032d1c7ed1001ac8e3be8800003f183e2c4551f8c2d1,0x1542aec80000fc1176400007e0b73200551f830d900000000cfc80188aa30b6400005515fb200002a895d9000021c4adc80000aa2566400007692b7200001f825f100001087ef8801547e0c344007e3b863e2c4551f8eed2,0x21c49dc8021c8024ec400000001ff2000000021f900001ce12bc80000ae097640000002bbb2000004803b900001d618dc800000056fe400000020bf200000010579000012c18d4800010d096e400e755061b200002a825d9,0xee19f880000923bf880000611b3e200003fcd9f1]
def bank5 := pageBank dict 7 376 45 #[0x17656e880000ba2b74400bb3c95aa2005d1e4ad51002a93279e0bd554792f54400aa3b923a200469e491a1002e8f248e8801eaaa24665548b3c923220055260f351003d5549ee4aa93c8b3cf0401084f1e7c2007aa78f361,0x361746ae8801b0be32f4400d43c90ba2005522c189969aa8f23348801747919b4400dd3b8d1a2006e9e466d1002e8f22ce880000863cfc400005f21fa20000224f3f1002fcf23368b1154772f34400aa4e1e782d0469e4bda1,0x1040cb8801540c00a6400aa3f031a2006a2a8c2d100000000adc8000093066a4000035033f00000350caf900000f209b880154790634400be3c833a2006a2e8f2d2001e4d40cf8001a87932bc400d43c93362006a2f8d5d1,0x7aaa8f26aa8801ea7932dc5548b3c9332200841e499b1003d4f24c98801748b3574401085f1aba2005f22ccbd1003d57c6aa8aa9428b3cf04009f459e7c20084284f3e1003d54279b08017ca145f040000470335200003510571,0x210657c800009f45fa4000084287d2007a9e43131003d57679a900000f5365c400f55d1e6a4f5551e4e5420000176a2e900000ba5174800aa3c8ffa200002f87fd1002ed166ae88000079337c401083c995e2000025cf3f1,0x174a1e880000be4ff440000409e7e200001dc0cf100001ba6c788017c790374400e03c89fa2006e9e44bd100000f252f8801ba79266c400dd5f1aba200702e8d5d1003817c65e8800000009ee4000000163e20000000cdf9,0x3857c6a68801c8ba3574400e45f197a2005d1a899d1002f8ca4ce8801746a2664400be329332200002ecd5d1001e49841c880000ba3574400005f197a200681e485d169b40f242c8801a67920e45a68d3c90b0200002ed43d1,0x2e8d4656880188be32f44010d5f197a200002e8cbd1000017465688017c6525f4400c85f197a2005f280cbc1000017ca0e080186ba3574400c35f197a30e80af8d55100405746ae880202be32f4400be499ab820070af8d5d1,0x69af91a6ac080174792674400ba3c933220069af89991000017a6ae880000be34f4400be4b1ab8200002f8d1d1003f17c6aa880188ba3574400c45d1a9a20086ae8d5d1003f1746aa8801c4ba3574400e25d1ab2200002f8cfd1,0x822a8f24cc8c3a0279264c400933c9334200581e499b1551e49840c88020679266c400d03c9336200469e499a1002e8f26568801a0be3574400d35d1aba20069af8cbd1002f91a6ae0b4da0be3564400d35d1ab220069af8cb91,0x622a8f24cc88018877266c400aa3b933a200551e497d100000ee4bf8801766a2664554792b1322200561e49991003f0f24c98bf154792644400bb3c9332200551dc9991002acf24cc8aa8f24c25e4400772612f62004a9e499a1,0x17665e8801407920f0400aa501e78200809e4d3710024cf265f0801766a2b54400793503be000681e4caf100234f265f0b4cf26a076c000d35d9ab22d3681e4cab168234f26ad0b4d1a7932e8400aa3c93322004b1e499a1,0x17c3ce880000bb1d74400005d0eba200551e4a7910037d766ac880188bb3574400fc5d9aaa20071aecd591622a8ee6a688012c7932f8400c43b995e200551dccad1000017865e8800ee6525bc4007732905a2003c92c83d1,0x70af8f203688017c7901b4400e15d1e5a400721e44fd1002f8f20ee8801a0ba3cb4800ba469e784d35f1e41d9169b417479493417c8d3ce09a6ba469e704007e1e44b51002e8f22468801c27912f4400e13c895a2005d1e437d1,0x712e92079c1311747913b4400fc3c89ea2005d1e4415100388f227e8801c47913e4400ba3c877a2005d1e43b91000017c3be88017c770c74400c45d1dda400622f8d9d100001746ce880174933cf0800be3c80fa30270af8f252,0x34cf20998b4d547907245f8d33c8d622d3551e465110038cf235c880154791764400d3551b32200469e41da1682a91a7941001a68d3668400be3c84aa2005d1e431d1002e8f2186880174963cf0800ba481e784e270ae8f292,0x310d86578801546c32b44006c3292de2003619482d100310d84dd8801546c26f4400003612fe200551b09b91001b09a4bd880000790a6c400933c86342000024cd9e10034cf21298801547907344008d3c863420000234d9e1,0x10677f880154770c34400bc3b863a2003b9b031f0622a8ee6c6880154772bd440000461b3c200692a8d99100349186cd0801887726ec400aa3b937a200551dc9b91001dc9a4bd880188bc3674400004b1b3c200622a8d8d1,0x3f0f226a880176790fd4400e33c89b22005d9e43991003f0f22d8880154883ce4400bb3c8caa2005d9e45b91551e4ee186880188bb3bb48007936063e0c4551e4d8d100001766ce880154792bd4400aa3c9372200001dc2571,0x15453ccb11547e3534400004b197d200621f8caf1002a8fc6568800fc6525bc4007e32905a2000024ccbe9000009841cc80000ae3cf440000411e6e2004b1e431a1002a90679e8801be791364400aa3c87322005d9e431d1,0x622a8f2616880154792564400aa3b861b200001b031f800311546c6c8011a79076a400004683b5200001a81df800001a0657c800008d32fa400d33503b700069b40cab9003411a6ad4801a68d32ea40000681337200002e8cad9,0x76aa8fc4ac8801da7e23ec588aa3092922aa309288e91002a8ae4ac8bb554612564400ed3091f62007695c9531000015414cc800007e0a6c400006216f6200002a8b7d1000012612d4800007d0a6c400fc3c8b632aa3f1e430d1,0x6b2a8fc0c48801acaa36644008e3f03342d455238fc82003591c6cd0b11547730b45acd45518522006a238c3a16b2a91c61c0801968e30e8588aa3f1292200621dc95b1002a8ee4ae8aa8fc4a23a4400aa3b92b22003b9288fb1,0x1246cf08000096096a40000571fba20000208fd71551f8ee1868800fc6c0c7c188aa3f1b1a20000238d9e1]
def bank6 := pageBank dict 6 125 45 #[0x2e9428be08017c9f45f0401085f28782007aaf9434100208a00cb80000065063e000ba3c831a2003c99418f0002f8d40ce8001a8ba3534400d45f195a2003c90819d000000f244f800000ba43f4400005f21ba2f555278f341,0x385746a68801c2be32b4400792103ba0d33c9081d9068234f242c080000bb1ff4400005d0ffa2007aaecd5517aaa8f24c8880000be3374400005f25fa2007aae8d551003d57c65a880176a145f05eaaa509e682007aa7cf361,0x34d744cc880174963570400005d1a3a2005d240d5c171385746a48b8974903560400e25d14f22005f258cbc1002e940656080000ba5070400ba499ab82005f24ccbc1002f8d403e8409c2be3514400e15f149a2e15f1a806d0,0x68234f26550b1154772624400aa3b92da2aa3b9309691001e4980ed80017c6a0774000d05d1a9a200682f8cad1002e91a6ae08017c8d32f05a6be3503b20d3682e8d49169b417c6548b417c8d35605a6ba469ab02d35f234cb81,0x311746c68c097c790194400e15f205a2005f20406d1002e8f20368801c27913b4400ba3c839a2d35d1e41c915f234f20ec0b41748d3ca0a04e13c894a2003b92c82d10000176a0e0800f265073c1a67932839608d3c9a81da0,0x20cd84dd80011a7904c85548d3c83902005d1e42551712e8f20348b8574903ca0988ba3c880a2e2709e44e9171240f227c080000ba4474400fc3c8762200711e43b91002e9101dc880000ba4464400ba3b861a2005f1b031d0,0x3f0f21c88801f8883cc4400bb3b861a2aa3c9b030d000311766c6880154833bb45547736061a0c4551dc9a91551dc9a4b48801786c0c740008336195e0003612c82d1622a8d84d48801546c25b440000419b3e0aa361349691,0xaa3f1b030d055238fc0c40b51548e30a0588aa3b92922aa3b9288e9176aa8fc4748bb5546123a4400aa36061b000001941cf80034cca0e5c0011a6a076a000d0469955200001301db8]
def bank7 := pageBank dict 5 33 45 #[0x682e91a6a40b417c8d32a05c4ba3500d20e15d240d481812f8d403280017c5201b4000ba3500da0005f19406d0469e4840ec0001eabb50d0400f55d28682007aaf93f41002089e0c38001746a0634000be32831a000002f889d0,0x2ecd81868001066c20b4000aa419b1a0aa419b09a905d240f20340b85207913a0400ba4421922005d220e981002e8d818682e91a79072051a793283940005d1a81cd0002f8ca0e6834d746a07241a6be3283920be469a81d80,0x469941ca8]
def bank8 := pageBank dict 4 4 44 #[0x5d2208890ba469a81c80be469941c80ba481a80680]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c8_0 : SafeN bank8 0 4 := OneRow.joinRows (book := book) (width := 11) noNext 0 [0x0,0x0,0x0,0x27a80b] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
theorem safe8 : ∀ i t, bank8 i = some t → ¬Possible full target t := pageAfter c8_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c7_0 : SafeN bank7 0 12 := OneRow.joinRows (book := book) (width := 11) safe8 0 [0x27a80b,0x0,0x0,0x27800b,0x23500b,0x117235016,0x0,0x26d00b,0x0,0x0,0x0,0x0] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c7_12 : SafeN bank7 12 12 := OneRow.joinRows (book := book) (width := 11) safe8 12 [0x11a800016,0x277816,0x80b,0x100b,0x800816,0x80b,0xa7a816,0x0,0x27a80b,0x66d016,0x100b,0x0] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c7_24 : SafeN bank7 24 9 := OneRow.joinRows (book := book) (width := 11) safe8 24 [0x27a80b,0x13d401816,0x0,0x11a800016,0x0,0x0,0x0,0x0,0x26d00b] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
theorem safe7 : ∀ i t, bank7 i = some t → ¬Possible full target t := pageAfter (appendSafe (appendSafe c7_0 c7_12) c7_24)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6_0 : SafeN bank6 0 12 := OneRow.joinRows (book := book) (width := 11) safe7 0 [0x11aa36016,0x13d400016,0x27a80b,0x13c000016,0x26d00b,0x80b,0x112401016,0x800816,0x66d016,0x100b,0x26d00b,0x9b400e79821] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6_12 : SafeN bank6 12 12 := OneRow.joinRows (book := book) (width := 11) safe7 12 [0x1124028048931b22e4498931262486e,0x117679016,0x8b801279021,0x8bb17002821,0x11a802016,0x11a803016,0x300b,0x11aa24816,0x8bb1a802821,0x22e80b,0x22e80b,0x0] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6_24 : SafeN bank6 24 12 := OneRow.joinRows (book := book) (width := 11) safe7 24 [0x300b,0x23500b,0x0,0x13cc03816,0x136803816,0x26d00b,0x8d51b004021,0x11a804816,0x1602405021,0x8d51b005021,0x580b,0x2404016] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6_36 : SafeN bank6 36 12 := OneRow.joinRows (book := book) (width := 11) safe7 36 [0x11aa79016,0x117635016,0x11722ec5d8bb1aa2e842,0x22ec5d8b91762e837,0x11aa79016,0x9eb1aa35021,0x191aa35021,0xc9eb1a80682c,0x117635016,0x23500b,0x23500b,0x13d635016] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6_48 : SafeN bank6 48 12 := OneRow.joinRows (book := book) (width := 11) safe7 48 [0x1d1aa79021,0x3e35016,0x1e03808021,0x3808816,0xf9eb1a80902c,0x120220427782c,0x11aa79016,0x117635016,0x980b,0x13d40a016,0x2804e77821,0x136a77816] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6_60 : SafeN bank6 60 12 := OneRow.joinRows (book := book) (width := 11) safe7 60 [0x23500b,0x0,0x23500b,0x1d3cc0a821,0x4da02a0400382c,0x2a0466d021,0x4e6d016,0x22ec5d8bb1aa2e837,0x0,0x0,0x20301696335807837,0x2d12408021] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6_72 : SafeN bank6 72 12 := OneRow.joinRows (book := book) (width := 11) safe7 72 [0x2d1a809021,0xa00b,0x23500b,0x11a804816,0x11a805016,0x11aa35016,0x580b,0xb80b,0xb80b,0xb80b,0x331a80c021,0x9df17269821] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6_84 : SafeN bank6 84 12 := OneRow.joinRows (book := book) (width := 11) safe7 84 [0x23500b,0x46a8d51726982c,0x11aa7a816,0xd00b,0x6a35016,0x23500b,0x20301b03535806037,0x371a806821,0x26c80b,0x8b91722ecf08d51726d04d,0x11722e45c8b91262e46a8b91262e06e,0xe00b] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6_96 : SafeN bank6 96 12 := OneRow.joinRows (book := book) (width := 11) safe7 96 [0xe00b,0xe80b,0xe80b,0x0,0xf00b,0xf00b,0xb80b,0x23500b,0x23500b,0x5c0e816,0xe80b,0xf80b] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6_108 : SafeN bank6 108 12 := OneRow.joinRows (book := book) (width := 11) safe7 108 [0x7c0e816,0xf80b,0x4ea8b93ca2e02c,0x46a8d51726982c,0x26d00b,0x13cc10016,0x9b40827c821,0x826d016,0x26d00b,0x0,0x89312635021,0x22480b] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6_120 : SafeN bank6 120 5 := OneRow.joinRows (book := book) (width := 11) safe7 120 [0x23500b,0x23500b,0x46a8d51aa2482c,0x45c8d51262e02c,0x0] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
theorem safe6 : ∀ i t, bank6 i = some t → ¬Possible full target t := pageAfter (appendSafe (appendSafe (appendSafe (appendSafe c6_0 c6_12) (appendSafe c6_24 c6_36)) (appendSafe (appendSafe c6_48 c6_60) (appendSafe c6_72 c6_84))) (appendSafe (appendSafe c6_96 c6_108) c6_120))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5_0 : SafeN bank5 0 12 := OneRow.joinRows (book := book) (width := 11) safe6 0 [0x224000891122244488d50ca2444889312224c488db126240bb,0x46c8911aa3602c,0x8d400224821,0x8d912400021,0x11aa3546a8d51aa354498d51aa3506e,0x117635016,0x112635016,0x23600b,0x93f1222445c891122244488d51aa35079,0x23500b,0x8b912400021,0x46c8d51aa3546c8b91b23646c8d926e36084] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5_12 : SafeN bank5 12 12 := OneRow.joinRows (book := book) (width := 11) safe6 12 [0x22e45c8b917224c6a8b91b236063,0x22e449893126364498931b236063,0x8bb1b23645d8d91b24d84d,0x11b23646c8931b23645d8d91b24d86e,0x134e3545c8d512224842,0x11b23546c8b91b23646c8d926e3606e,0x11aa2e816,0x45c8d91b224c5c8d91b236058,0x4ef8d51263502c,0x112401001891122354488911b23606e,0x13be3546a0031a801842,0x46c8b91700102c] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5_24 : SafeN bank5 24 12 := OneRow.joinRows (book := book) (width := 11) safe6 24 [0x8b91722e45c8b91722e04d,0x22e45c8b91722e45c8b917235063,0x11263646c8d91263645c8d91b23606e,0x11722e45c8b91aa2e042,0x22e45c8b9172354488b91762e063,0x4d38d91700202c,0x58d51b22402c,0x68d51b22482c,0x30058d912403837,0x134e3546a8d51aa24842,0x11aa3546a00b34c04042,0x4da01001c0202c] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5_36 : SafeN bank5 36 12 := OneRow.joinRows (book := book) (width := 11) safe6 36 [0x101804cad96300403042,0x1312003821,0x45c8b91762e45c8b91722ecf08d51726d084,0x22e45c8b91722e45c8b91722445c8b91222e08f,0x46a8d534c0502c,0x9b402a76821,0x11722e45c9b71722e46a8b91722e45c8d51262e09a,0x22e45c8b936e2e46a8b91722e063,0x46a8d51aa3546a8d51223546a8d512219084,0x8b91722e45c8b91722e45d8d51222e079,0x22ec5d8b91722e45d8bb1762e863,0x45c8d51722e4dc8b91722e45c8b91763545c8d5170058b0] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5_48 : SafeN bank5 48 12 := OneRow.joinRows (book := book) (width := 11) safe6 48 [0x11aa3546a8d52d63546a8d50ce354488d51aa3509a,0x8b91722e4db8b91723545c8b91722e46a8d51262e0a5,0x11200780e01b12224c5d891120064488911222409a,0x112008810891122244488651222444889112224448019122240c6,0x46c9971a80682c,0x46a02003a6582c,0x8d404409021,0x44802912009c488911262e4488911222ec5c891120060b0,0x23546a0271200a837,0x11b23644802d1a806842,0x23646a02803e36037,0xbc4889112224448891122244488911aa3508f] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5_60 : SafeN bank5 60 12 := OneRow.joinRows (book := book) (width := 11) safe6 60 [0x46a8911aa3502c,0x2f2f235021,0x8d51aa240138b93c62404d,0x8b91a80b8188b92d80884d,0x23546a02b1b26c837,0x8d51aa35021,0x11aa350168b93ca36042,0x3004a36021,0x8d40663546c8d51aa3645c8d51aa2e46a8bb1b2240a5,0x11700d016,0x8b91ba034049080666004d,0x11ba034048e406a60042] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5_72 : SafeN bank5 72 12 := OneRow.joinRows (book := book) (width := 11) safe6 72 [0x13761aca996f2da1a842,0x8bb1ba2c40496f3000a04d,0x23546a8d51aa3546a8d51aa2e46a8911722408f,0x11ba2c40496f3000c042,0x22e45c8b91723545c8b917618c488d51222408f,0x11b26c816,0x11aa6c816,0x11aa35016,0x23546a8b93ca36037,0x46a8d51aa3546a8d51aa3546a8d512624884,0x8b91722e45c8b91722e4318b917224879,0x46a8d91762402c] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5_84 : SafeN bank5 84 12 := OneRow.joinRows (book := book) (width := 11) safe6 84 [0x45d8d51b22e82c,0x22ec6c8d91b22e837,0x4498d51aa3502c,0x8d51aa3546a8bb1723504d,0x8931b236021,0x11aa35016,0x46c8d51222e82c,0x8d51aa3545c8d51aa3546a8d51262e079,0x23545c8d51aa3545c8d51722e063,0x22e4488d517636037,0x11723645c9671762e46c8ba03a3646c8d91b23009a,0x8bb1b2364b38bb1b23645d8bb1b22e00f8d91b2360a5] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5_96 : SafeN bank5 96 12 := OneRow.joinRows (book := book) (width := 11) safe6 96 [0x23646c8bb1b2364498bb1b22e0128d91b23608f,0xdc4893f1222444889112224063,0x279c6c8d927e3646c8d91b236063,0x279c6c0371b00e037,0x269c5c8d91700e837,0x8d51b2354698d51b22ec5c8d91b230079,0x45d8d91b234c6c8d91723646a8bb17236084,0x22e45c8b91723649f8d51722e063,0x11b23646c8d91263646a8bb1723606e,0x23546a8d51ea3546a8d51722e46a8d50ca2408f,0x8d51aa3d4498d51aa3545c8b91b235079,0x8b912224021] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5_108 : SafeN bank5 108 12 := OneRow.joinRows (book := book) (width := 11) safe6 108 [0x8d917236021,0xf46a8d917624037,0x1f8d51b22e82c,0x8a364498b91b00f8218d912624c498931241009a,0x3e07a3646c8d91741184d,0x44804a09224448893172244488bb17224084,0x23646a0491b224037,0x23645d8d409624837,0x23600b,0x11aa24016,0x23500b,0x8bb176244f28d809a2ec6c8bb1222446c8bb1b22ec6c8911221945d8d91822e8fd] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5_120 : SafeN bank5 120 12 := OneRow.joinRows (book := book) (width := 11) safe6 120 [0x11aa3644904f1aa3645d8b91227a46c8d91b22e89a,0x8d51b27a021,0x46c8d91223602c,0x8d51aa3546a8d31aa3546c8d51aa354698d51aa3646a8d51aa24c6c8b91b0138fd,0x11aa3545d8d51aa3546c8d91b22ec5c8d91b01309a,0x46c0511aa7902c,0x8bb1b224021,0x8d91b224c6c8b91aa3d46a8d91263546c8b91b2360a5,0x8d91aa3646c8bb1723604d,0xae3646c8d31b23645c0540a6354698d91b23609a,0xfc5d8d40b22e837,0x45d8d91b234c6c8931b23646a8bb17236084] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5_132 : SafeN bank5 132 12 := OneRow.joinRows (book := book) (width := 11) safe6 132 [0x5c0b635021,0x45d8bb1762ec5c8bb1b23601f8d91762e884,0x117636016,0x11b23646c8d91263646a8bb1723606e,0x112016c6c8911b2244488bb1723606e,0x8900b814448893172244488bb17224079,0x23546c8d91b22ec5c8d91b230063,0x11b23646c8d91263646a8bb1723606e,0x13d417c6c8911b2354488d51b23606e,0x11aa354498d51aa3546c8d51b01786e,0x8d91b017821,0x19031061122244498b9122244488911222408f] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5_144 : SafeN bank5 144 12 := OneRow.joinRows (book := book) (width := 11) safe6 144 [0x11a819c6c8d51a63546c0611b23646c8d91b23009a,0xd23646c8d31b23645c8d80c417c6a8d91b23609a,0x680ce360329eb1b01a84d,0x22403706d122244498b9122244488bb1722408f,0x1c46a06d1b224037,0x1cc5d8d40dc17837,0xe41c46c8d93d41d042,0x8d91b23546a8d91a6364498d51b23546c8d91aa350a5,0x93f12224448891122244488d51aa35079,0x4d38d51aa3546a8d53d41d858,0x46a8911aa3502c,0x5e5e016] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5_156 : SafeN bank5 156 12 := OneRow.joinRows (book := book) (width := 11) safe6 156 [0x4498d51aa3602c,0x127e24448891122244488911aa3506e,0x23500b,0x127e35016,0x24fc48891122244488911aa35063,0x1e46a8d51aa35037,0x1e46a8d51aa35037,0x46a8d51aa3546c8d51aa35058,0x791aa3546c8d51aa3504d,0x8d51aa3546c8d51b26584d,0x8d51aa2e46c8d51aa3504d,0x46a8d51aa3545c8d51aa35058] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5_168 : SafeN bank5 168 12 := OneRow.joinRows (book := book) (width := 11) safe6 168 [0x46a8d51aa3546c8d51aa35058,0x46a8d51723546a8d517235058,0x23546a8d51aa3545c8b91b235063,0x3d8d51aa3502c,0x3d8d51aa3502c,0x7c0f635021,0x3e8d51aa3502c,0x3e8d51aa3502c,0x24fc48891122244488911aa35063,0x8d51aa3546c8d51aa3504d,0xfe3544806127e65842,0x269c6a07f1723544806406c20063] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5_180 : SafeN bank5 180 12 := OneRow.joinRows (book := book) (width := 11) safe6 180 [0xfe3546a0673cc20842,0x27546c8d91b2364498d932e65c6a8d91b23608f,0x1368208400760d40e042,0x11aa3544806d17265842,0x11aa3546a07134c21042,0x26d0420760e80e837,0x22e4498931aa24c498d912624863,0x11aa3544804917265842,0x117224016,0x8d91b23645c8d91b23646c8d810e36079,0x11b23645d8d91b23646c8d91b02186e,0x23546c8d51a63546c8d91b22ec5c8d91b02188f] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5_192 : SafeN bank5 192 12 := OneRow.joinRows (book := book) (width := 11) safe6 192 [0x448b91b22e02c,0x44989211224c498931262e45c89312634884,0x46a0891aa3502c,0x8d51b2354698d51b22ec5c8d91b230079,0x224c498920f6354498d312624c498931aa3508f,0x46a8d51aa2e02c,0x11aa3544805117265842,0x1f46a07b1762e037,0x27546c8d91b23644999732e354698d91b23608f,0x8d91b2364499ed1b23646a8bb17236079,0x117636016,0x23646c8d91b224c6c8d9176354698bb1723608f] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5_204 : SafeN bank5 204 12 := OneRow.joinRows (book := book) (width := 11) safe6 204 [0x11aa3546a8d51a62e46c8d51aa3506e,0x8bb1aa3646c8d51b23646a8bb1b236079,0x8d91aa3646c8d51b23646a8bb1b236079,0x8d91aa3646a8d91763604d,0x46c93f1200102c,0x8b1b23644989312624c4989312624879,0x224c498d91b236037,0x8931b23646c8931b23646c8d91b236079,0x46c8d91b23649f8d91aa35058,0x8d30a034ad9091d01884d,0x8d30a030479093581904d,0x8d01a568489631d01a04d] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5_216 : SafeN bank5 216 12 := OneRow.joinRows (book := book) (width := 11) safe6 216 [0x2444808f1b01a837,0x8bb1ba034049090041b84d,0x101824cad9630041c842,0x931201d021,0x951b235021,0x101825cc30950040f842,0x23545c8d51aa3545c8d51a826063,0x274488d412e3544989213410063,0x1390274f708b25811042,0x25c6a89117411837,0x8bb1ba034049090041284d,0x4f8d912634c6c8d91263646a8bb17236084] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5_228 : SafeN bank5 228 12 := OneRow.joinRows (book := book) (width := 11) safe6 228 [0x9f1b028021,0x101a4285196300427842,0xa312028021,0x11b23546c8d917636042,0x11aa354498d51a82ac6a8d51b02a46a8b814c2909a,0x23646c93e1502b037,0x1623646a8d9172248578d91b02a46a8d91b23609a,0x2546a9091b02a037,0x16624c5c89312624c498d91b224c498931263489a,0x11aa3646a8d9126364498d927e350558d91aa3509a,0x46a0b31aa3604a8d92c62e858,0xb539a034c30af1e01504d] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5_240 : SafeN bank5 240 12 := OneRow.joinRows (book := book) (width := 11) safe6 240 [0xb501a6185b0b11e01584d,0x8bb1ba034049090041604d,0x11ba0340490900417042,0x46c8d9126364498d91b2248518bb1b236084,0x1442e016,0x22485c8911222444889112224063,0x46a8d51aa3546a8d51aa2e46a8d512224084,0x46a8d51aa3546a9d51720345c0bb17258c5c9ad34e390b0,0x8b91722e05d8b91722e45c8b91722e45d0bc11e3546a891170200d1,0x8d51aa24c6a8d51723546a8d51aa36079,0x23545d8d51aa3d46a8d51722e063,0x22e45c8b91722ec5c8b91aa36063] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5_252 : SafeN bank5 252 12 := OneRow.joinRows (book := book) (width := 11) safe6 252 [0x45c8b91722e4498d517224858,0x8b91722e45d8b91762e45c8d51ea36079,0x22e45c8bb1722e45c0bb1722ecf08d51726d08f,0x8b91722e45c8b91722e05e8b91222e45c891172198a5,0x46a8d51aa3546a8d51aa2e46a8d51222e084,0x22e45c8b91723545c8b917618c488d51aa2408f,0x45c8b91762e45c8b91722ecf08d51726d084,0x45c8b91722e45c8631722445c89117219884,0x8d51aa3546a8d51aa3545c8d51222e079,0x45c8b91722e46a8b91722ec318911aa24084,0x45c8b91722e45d89117224058,0x608d51a82f82c] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5_264 : SafeN bank5 264 12 := OneRow.joinRows (book := book) (width := 11) safe6 264 [0x23546a0c11aa3546a8b91b235063,0x628d51a83082c,0x18c31016,0xc71aa35021,0x224c488931703244989312624863,0x46a0c91a83282c,0x44989312224c6a0c51263544989312624884,0x8d51aa2e021,0x8d51aa3546a8b91aa350638d418a2e079,0x11aa3546a8d51aa3545c8d51222e06e,0x9f1b033021,0x33c6a8d51aa35037] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5_276 : SafeN bank5 276 12 := OneRow.joinRows (book := book) (width := 11) safe6 276 [0xcf1aa3546c8d51aa3504d,0xd00f635021,0x688d51aa3502c,0x46a8d51aa3546a8d51aa2e46a8d512224084,0x8d51aa24c6a8d51723546a8d51aa36079,0x46a8d51aa3546a8d51aa2e46a8d51222e084,0x45c8b917224c6a8b91aa35058,0x45c8d41a23503d09f17034858,0xd219830821,0xa312033021,0x45c8b91762e45c8b91722e8518d41a834884,0x354488d51b030837] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5_288 : SafeN bank5 288 12 := OneRow.joinRows (book := book) (width := 11) safe6 288 [0x22e45c8b91722e45c89117224063,0x8d51aa3546c8d51aa3504d,0x11722e45c8b917224c6a8b91aa3506e,0x35c6c8d91b224c6c8d91263646a8bb1723608f,0x45c8d41ac3602c,0xd814030821,0x101a4286d96300435842,0x22e06d8d81a836037,0x8d51aa3546a8f51b22e46a8b927e5a879,0x112624c498931b22e4498931b23486e,0x4ea8b91722e06e8d527e3545c96b3d22e084,0x46a8d51aa3546a8f51aa2ec5c8d51aa2ec5c8d51aa2ec6a8b93b4370dc] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5_300 : SafeN bank5 300 12 := OneRow.joinRows (book := book) (width := 11) safe6 300 [0x8d51aa3546a0df1b24fc6a8b927e5a879,0x13ce3646c89327e4fc6a8d91b23606e,0x8b912624c498d91b224c4989312634879,0x8d91b2364498d927e3506f8d91aa35079,0x8d81b64f821,0x11aa3546a0df1aa3649f8d51724f86e,0x11b2364498d51b24fc6a8d91aa3506e,0x6a93f1aa3602c,0x11722e45c8d51722ec318911aa2406e,0x89327e244488911aa2443389112224079,0x23546a8d51aa3546a8d51aa24063,0x45c8b91722e45c8b91722e058] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5_312 : SafeN bank5 312 12 := OneRow.joinRows (book := book) (width := 11) safe6 312 [0x23546a8931726c837,0x44989312624ced89312624c498b917224884,0x46a9db1aa3502c,0x2354498d512624c488d512624c498931aa3508f,0x46a8d51aa2e02c,0x23546a8931726c837,0x4488d51222e02c,0x46a8d51aa3545c8d91aa35058,0x8d51b23546c8d51aa364498d51b23546c8d9172350a5,0x134e3546a8d51a838042,0x1c63546a89334e6c842,0x134c38c6a89334c39042] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5_324 : SafeN bank5 324 12 := OneRow.joinRows (book := book) (width := 11) safe6 324 [0x38c6a8d53cc39837,0x26d0730e41c276837,0x23546a8931726c837,0x46a8d534c3a02c,0x4da0e81c27682c,0x11722e45c9b71722e45c8b91722e46a8d51262e09a,0x9b51722e4498911243904d,0x3a80b,0x3a80b,0x11b03a816,0x8d51aa3546c8d51aa3504d,0x8b91aa24021] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5_336 : SafeN bank5 336 12 := OneRow.joinRows (book := book) (width := 11) safe6 336 [0x45c8911722402c,0x23546a8d51aa3546a8d51aa2e46a8bb3e67c08f,0x22e45c8b917224837,0x8b91722e45c8b917218c6a8b91b624879,0x23546a8651aa2446a8d51aa24863,0x46a8d51aa1946a8d51aa24858,0x45c8b917218c6a8b917224858,0x11722e45c8910c62ec5c8d51723686e,0x8d51aa3546a8d51aa3684d,0x22487689312635037,0x23507689312635037,0x23546a8911aa3646a8d50ce24863] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5_348 : SafeN bank5 348 12 := OneRow.joinRows (book := book) (width := 11) safe6 348 [0x4480ed1222444889112224058,0x1122354488911aa2446a8911aa2406e,0x8921de24821,0x46a0ef1263502c,0x3c46a8d51aa35037,0xf11aa3546c8d51aa3504d,0x3c07789112224448891122244488911221908f,0x1e635016,0xf31aa35021,0x3cc6a8911aa244328911aa2446a8911aa3508f,0x46a8d51aa3546a8d512619c6a8d51aa24884,0x11aa3507a8d51223546a8d51aa2486e] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5_360 : SafeN bank5 360 12 := OneRow.joinRows (book := book) (width := 11) safe6 360 [0x11aa3546a0f51aa354488671aa3546a8d51aa2489a,0x46a8d51aa3546a0f51aa244328d51aa24084,0x22e46a0f31aa24037,0x46a8d51aa3546a8d51aa2e46a8d512224084,0x46a8d51723cc5c0f71727745c9ad1203d084,0x22e45c8b81ee2e45c8b91722e46a8d51262e08f,0x8d51aa24c6a8d51723546a8d51aa36079,0x8b91722e45c8b81ee2e45d8d51222e079,0x46a8d51aa3546a8d51aa2e46a8d51222e084,0x22446a8911703e037,0x3e00b,0x45c8911203e02c] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5_372 : SafeN bank5 372 4 := OneRow.joinRows (book := book) (width := 11) safe6 372 [0x8b91722e45c8b91aa2e4338b91aa24079,0x8d51aa3546a8d51aa3504d,0x8b91722e45c8b917218c6a8b91b624879,0x8d51aa3546a8d51aa3545c8d51222e079] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
theorem safe5 : ∀ i t, bank5 i = some t → ¬Possible full target t := pageAfter (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe c5_0 c5_12) (appendSafe c5_24 c5_36)) (appendSafe (appendSafe c5_48 c5_60) (appendSafe c5_72 c5_84))) (appendSafe (appendSafe (appendSafe c5_96 c5_108) (appendSafe c5_120 c5_132)) (appendSafe (appendSafe c5_144 c5_156) (appendSafe c5_168 c5_180)))) (appendSafe (appendSafe (appendSafe (appendSafe c5_192 c5_204) (appendSafe c5_216 c5_228)) (appendSafe (appendSafe c5_240 c5_252) (appendSafe c5_264 c5_276))) (appendSafe (appendSafe (appendSafe c5_288 c5_300) (appendSafe c5_312 c5_324)) (appendSafe (appendSafe c5_336 c5_348) (appendSafe c5_360 c5_372)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_0 : SafeN bank4 0 12 := OneRow.joinRows (book := book) (width := 11) safe5 0 [0x44500511400c4588b1163542b88b1140044588b1aa2444589111611c4888b12222908,0x224c4588a00e22c4588b12236c4589108e22c6c88b12224c458911162280088b11622c4588b1162293f,0x8931262446d893126244238931b224c4889312624c488931262480189312624c4989312624929,0x89112224c48891120018028911223544889112224448891122248d1,0x11aa3546a0091aa3546a8d51aa36c488d51aa3546a8d51aa15c6a8b91aa15c6a8d51aa354488d50ae3546a85717224c338b9122191a2,0x11263645c8931263546c8d51aa22c498931aa354498931b63544989313a24c498d51262491e,0x224c6a8d9126354498d40123546c8931aa2ec698d400a24c498d51aa24c498931b624c498d51262493f,0x23646c8d91aa3d46c8911b63646c8d91b23646c8d91b2360bb,0x8d91b23646c8d912236c6c8d912636c6c8d91b23645d8d91b22e46c8d91b2360fd,0x11263546c8931b22e4498d401224c6a8d512224c6a8d512624c6a89312636c498931aa2491e,0x46c8d9122364499651b224c6c8931b224c6c89d126364498d9126364488d915224c4889312619c498d912624c338931262718c,0x2364498d912624c6a8d912635449857126354338931263546c8b91aa3644989312636913] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_12 : SafeN bank4 12 12 := OneRow.joinRows (book := book) (width := 11) safe5 12 [0x23645d8d91b234c6c8931b63646c8d91b23646c8bb172360bb,0x2364488d91263646c8d912636c6c8d91b23646c8bb172360bb,0x4498d512636449893126594498d512636c498d512624c6d8931aa3645c8d51b224908,0x11b23646c8d91b224c6d8d91b2364498d91b23646c8bb172360c6,0xb1164ec4588b11622c5c88b11622c4588b1aa22c4588b152354458d31aa350fd,0x8931140344588b11622c488471163542b88b11624c4589111622c4588b11622c4588b1aa35129,0x224c4989312211c498d50ca24c4989312624c4889312624c9d89312624c498931aa35113,0x2244498911222400600b12224448891122354488d5122354488d31aa350e7,0x44891111622c6a88b116354458d511615c458b911622c498d51aa350dc,0x22448888b116354458b9116354458571162e44588b126354458571aa350e7,0x8931222446a8931162446a8910ae2e448891126354488651aa350d1,0x89001e22c458d911622c6c88b12222c6d89311622c49893116228d1] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_24 : SafeN bank4 24 12 := OneRow.joinRows (book := book) (width := 11) safe5 24 [0x448911116354458d511622c6a88b1140444989311636c4988b12622c498931aa35108,0x11224444588b11635445867116354458db1162e44588b126354458571aa350f2,0x89122222c6a88b1aa3504d,0x89002622c6a88b116354458d511615c458b911622c498d51aa350d1,0x24f8099111aa444889111aa440058d522236c888b92ba5cc498d51aa350e7,0x1122444458d51aa35042,0x93f1224fc488d51aa3504d,0x111624c489431262444989108e24c4884712622c4989111622c9c89312211c458911222444889112211c4889108e244488910ae159a2,0x2244498d512222cd18931162446a8910ce2446a8911b62e448891126354488651aa35113,0x111624c4888b34635449013122354488911aa2446d8b9122244498d51aa350f2,0x4490131223502c,0x111624c489431262444989108e24c4884712622c4989111622c9d89312211c458911222444889112211c4889108e244488910ae159a2] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_36 : SafeN bank4 36 12 := OneRow.joinRows (book := book) (width := 11) safe5 36 [0x49f8d51222e45c893126354458d51aa24084,0x88a02a22c4588b1aa22c4588b1761cc6a88b12222c5c88b1aa244458471723544888b17222c450011aa35155,0x112624c458931aa24c6a8d51723549d8931240089a,0x15172350058911200144997312624879,0x224c49891126354498d402a3546a00d02c0188f,0x44891111622c6a88b116354458d511615c458d512222c608b911622c498d51aa35108,0x4488d51722e449893126354458d51aa24084,0x8b91722e4d18b91722e4488b91762e45c8b91722e45d8b90e62ec5c8b91722445c8731762e45d8911762e4398930ce19981,0x4498d51263544989317668c6a893126354498db2223546a89312636c5c89312624c498931aa35134,0x8d91b222c4889202e364498d91262746c88b11615c498d912615c6c89311622c398d912636c4589d12624c498931b6274a68931b6361ad,0x8d91b2244498931b6364498d912224c498d91263644989d1b224c488910c6364498db12236c4989312624c6d8931b636181,0x8d91b2244498931b224c6d8d912224c498d9126364490171b224c488db12218c6c8931b62444989312624c6d8931b636181] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_48 : SafeN bank4 48 12 := OneRow.joinRows (book := book) (width := 11) safe5 48 [0x2244498d912636c6c8931b2364498db1b23646c8d91b23645c8d91b2360e7,0x11722e45c9a31722e45c8911722ec5c8b91722e4398b91762e4398bb17215c5c8b91222e4398bb1722ec4989313a27176,0x45c8b91700645c8b9172244498bb1722e45c8b91722ec5c8731762e45c8b91762e45d8911762e43989313a27160,0x22e45c8b93462e45c8b91222e45d8b91722e45c8731722ec5c8b91722445c8731762e45d8911762e4398930ae1596b,0x8b91722e45c9a31722e45c8911722e45c8b91722e45d8b91aa2e46a8b91aa350fd,0x45c8b91722e4d18b91722e45d8b91722e45c8911722e4498b91aa350dc,0x11722e45c8b91222e45d8b91722e4d18b91722ec5c9a31762e45c8b91222400d8bb1723345d8911762e4d18930ce19976,0x8d91b22444989203a364498d91262746c89112624c548d9126364498911223644889112624c499371b224c498db13a53181,0x89317224c6a8931aa2e45c8911262e449893126354498ef2223546a89312407c5c89312624c4989312405955,0x11722e45c8b93462e45c8b91722e45c8b91aa24c6a8b91aa350c6,0x4458931aa24c6a893126354498ef1223546a89317224c4989312624c498db1aa35108,0x11b2364488a912624c6c8931b636448893126364498d91240746c89312236c488d9122364498931264dc6c89312636976] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_60 : SafeN bank4 60 12 := OneRow.joinRows (book := book) (width := 11) safe5 60 [0x891126364498db1b224c6c8d912636c6c8d91b23646c8d9176360d1,0x8d91263646c8d3126364498931740646c893126244498da01e3644989312636c498d912624c498931b236155,0x848888b1aa22c6a88b11622c5d8731aa22c4588a0223544589111611c4588b12222c4588b1aa3513f,0x134e24c6a8931aa24c498bb346354499112223544989312636c4989312624c498931aa3511e,0x134e3545c8b804224c6a88b1aa2406e,0x1116444458d51163544588b1162ec398d511622c488d511615c4588a0223546a89111611c5c88b12222c4588b1aa35176,0x93f1aa2e45c893126354458d51aa24079,0x222c8888b1aa22c6a88b11622c5d8731aa22c488d511615c4588b2723546a89111611c5c88b12222c4588b1aa3516b,0x23646c88b122248118d91263644989d1b222c458931b224c6c89311622c398d912636c4589d12624c498931b6274a68931b636197,0x1126354498931aa24c498d512636c888d51aa24c498db17224c4989312624c490231aa3511e,0x224c498d51263544989317668c6a893126354498db2223546a89312636c5c89312624c498931aa3513f,0x94498d512624c6a893126354498da0263546a89312636c5c89312624c498931aa35113] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_72 : SafeN bank4 72 12 := OneRow.joinRows (book := book) (width := 11) safe5 72 [0x128b91aa24c6a88b1aa24058,0x46c8d912224c498db1b224c6c8931b636448893126364498d912407c6c89312236c488d9122364498931264dc6c8931263698c,0x224c498d91263644989312006c6c893126244498db222364498d912624c498931b236113,0x8931aa24c6a8931262ecd18d5126354498db2223546a89312636c5c89312624c498931aa35129,0x112624c6a89317668c6a89312624c888d51aa24c5c89312624c498d51aa350f2,0x4a3545c8b91aa24c6a9111aa2406e,0x89312624c6a8931262ec398d512624c888d51aa24c5c89312624c498d51aa350fd,0x445911116354458d511622c5d8731aa22c488d511615c4588b2763546a89111611c5c88b12222c4588b1aa35160,0x224c498d51263544989317668c6a893126354498db2223546a89312636c5c89312624c498931aa3513f,0x46c8d912224c498db1b224c2b8d912224c498d91263644989d1b224c488910c6364498db12236c4989312624c6d8931b63618c,0x8d91b2244498931b224c6d8d912224c498d9126364490231b224c488db12218c6c8931b62444989312624c6d8931b636181,0x2244498d912636c6c8931b2364498db1b23646c8d91b23645c8d91b2360e7] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_84 : SafeN bank4 84 12 := OneRow.joinRows (book := book) (width := 11) safe5 84 [0x222c48891126244498911262444989111611c4589312222c2388b34622c488911222443289112211c48891122244238930ce19997,0x23546a89312211c6a8d51aa24c4989312224c498931aa350bb,0x1120094458d511622c6a88b116354458d51163bc4588b346354458b911622c458d51aa3511e,0x11b23646c8d91b224c6d8d91b2364498d91b23646c8bb172360c6,0x4498d512636449893126594498d512636c498d512624c6d8931aa3645c8d51b224908,0x89204a35021,0x2244498d912636c6c8931b2364498db1b23646c8d91b23645c8d91b2360e7,0x224c6a893126354498d5126354498d5126354498571223546a89317224c4989312624c498db1aa3513f,0x45c8b91722e4618b9172244318b91762e45c8b91862e45c89108e2e45d8471722e4318b91222e45d8b91222445d8b91222418c,0x22e45c8b91722e45c8b9172244238b91722ec238b91722e45c8b91722e45c8731722e45c8931862e45c8bb1722e16b,0x4498d804e2e449893172364498b912624c5c8931262e4498931b24d8dc,0x46c89317224c490271262e45c8d91262e44987312624c5c89312630c498931262e4498931b24d934] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_96 : SafeN bank4 96 12 := OneRow.joinRows (book := book) (width := 11) safe5 96 [0x46c8d912224c498d912409c6c8931b224c6c89d126364498d91263644989112211c6c89312630c498931b624c498931263698c,0x1122440148d511622c4988b1aa22c6a8d512622c5c8d512222c238b9126240f2,0x1122444458d511622c4588b1aa22c6a8d511615c498b91aa22c458b912622c458930ce2411e,0x44889312222cd18911aa24c4988b1a80a4488d51aa2442b893172354488b9126244488930ce24134,0x8912200b46a88b11622c458d517222c458d51aa22c2b8931162e46a88b116228158b912622929,0x89005e22c458d91162e4458d91aa2e44588b12622c5c88b12624c4988b1140a8fd,0x8b91722e45c8b91723545c8671722e45c88b1aa2e45c8d5126228d1,0x8b91722e46a8b91722e46a8d51722e45c88b1aa2e45c8d5126228d1,0x8b91722e46a8b91722e45c8b91722e45c8b9172248a5,0x45c8b91722e45c8b917611c5c8b91721cc5c8b91722e45c8b9172248dc,0x22e45c0311722e45c8b91722e45c8b91262e45c8bb1722e45c8b9172350e7,0x45c8b80662e45c8b91722e45c8b917224c5c8b91762e45c8b9172350dc] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_108 : SafeN bank4 108 12 := OneRow.joinRows (book := book) (width := 11) safe5 108 [0x11722e45c8b9172240198b91740c45c8b917230c5c8b91722e4618b917224c5c8b91762e45c8b91723514a,0x8911222445c8931262e4498b917235079,0x11722e45c8b917224c618b917630c5c8b91722e4318b91722e45c8b91722e8f2,0x45c8b91722e4618b9172240188b91762e45c8b90e62e45c88b1722ec5c8c317218c5c8911722ec5c8631222445d8b91222e18c,0x11722e45c8b91862e45c8900662e45d8b91722e4398b91722445c8471761cc5c8b90c62e4488b90c62ec398b91222445d8b91222e1a2,0x11722e45c8b91722e4618b91722e45c8900662ec5c8b91722e0c6,0x8931b00d45c8931262e4498d91262e44988b11624c5c8931263645c89312624c498931b24d929,0x2364498b91262481a8d91262e4498c3126364498b91261cc4902f1b224c5c89312630c498931263645c89312624c498931b24d997,0x45c8b806e2e45c8b91722e46a8b91722e45c8d51722e4498931aa2e45c8d512624908,0x22e45c8b91740dc6a8b91722e4d18b91aa2e45c8b90e62e45c8d51722e4498931aa2e45c8d51262493f,0x45c8b91722e4318b91722ec5c8b917218c5c8b91262e01b8bb1722e45c8bb1222e4338c312624c5d8b91262e160,0x89317224c498d91262e4498c3126364498b91261cc499111b224c5c8931263645c89312624c498931b24d955] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_120 : SafeN bank4 120 12 := OneRow.joinRows (book := book) (width := 11) safe5 120 [0x11722e45c8b91722e4498c31722ec618b91722e45c8b917630c5c8b917224c5c9a317668c5c8931262ec5c89317219976,0x45c8b91722e45c8b91722e45c8b91722e4498b91722ec5c8b9172350dc,0x4488b917224c498b91262e44989d1763645d89112624c4989312624c498b91262e108,0x224c5c89312624c5c8b912624c5c89335e24c5c89312624c5c893172198e7,0x8b91722e45c8b917224c618b91762e4618b91722e45c8931862e45d8b91862e45c8931722ec238b912624c5d8b91262e181,0x224c498d517224c6a89312624c5c8d512624c6d8b91aa24c49893126248e7,0x8931aa24c498931aa24c6a8931262e46a89312636c5c8d51262e4498b9126248fd,0x46a89312624c498d51262e46a893172354498b912624c4e8b9126248dc,0x112624c6a89317624c6a89317224c498b91aa24c5c8d51262e4498b9126248f2,0x46c87f01e46caa80702e1f858,0x22e46a80f01a0240380302e01063,0x23645c80f0d63dca980702e1a863] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_132 : SafeN bank4 132 12 := OneRow.joinRows (book := book) (width := 11) safe5 132 [0x89122222c458d511622c458d511622c4588b11622c498d5116228d1,0x224c498d51b224cab8931aa24c499111aa3544989312624c498d51aa350e7,0x46c8911263646c8d91b224c6c8d91b2364498d91aa350b0,0x11b23646c8d91b224c6c8d91b2364499571b2364888d91aa350c6,0x46a8d51ea3546a8d51aa3547a8d51722e46a8d51aa3d46a8d51aa2e4b38d51aa3546a8d51763542b8d51aa2e46a8b91aa1598c,0x8d51722e45c8b91aa3545c8d51ea2e45c9b11aa3546a8b91aa15c6a8b91722ec318d51723545c8471723545c89117211981,0x23545c8d51723545c8b93623546a8d51723542b8d51722e45c8b91723545c8b91763545c8d51722e46a8b91222e16b,0x46a8931aa1946a8931aa24c6a8d912624c6a8931aa3645c8d51b224c9b89312627108,0x1126354498931aa364499571262e4498d5126354498d51b22e46c89326e248f2,0x11b224c6c893122194498d51aa364498b9126354498571aa24c6a86712624c6a8d91723546c89326e2494a,0x224c5c8931262e4498b9122364498b9126354498b912624c498931b24d8e7,0x46a8931aa24c5c893172364498bb08e3544988b1aa15c6a8d51262e44989312624c6a8b91aa35134] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_144 : SafeN bank4 144 12 := OneRow.joinRows (book := book) (width := 11) safe5 144 [0x11b23546c8d51b22e46c8931b23646c8d91263542b8d91aa350c6,0x46a8931aa24c6a8651b224c498d51223546a8b912624c498931aa24c2b8b91aa35108,0x4498931aa364498931aa24c5c893122354328d51aa2e44989312624c6a8b91aa35108,0x23546a8d51aa3546a8d51aa2445c80d1700e45c96317237c5c8df116000e7,0x45c8b91700e45c8b91722e46a8b91722e45c8b9172354488d517218c5d8d51222e108,0x45c8b91aa2e45c9b11aa2e46a8b91722e45c8b91aa2e45c8bb1722ec6a8b91aa2e46a8b91222e134,0x1d8b912222c8888b17222c458b90e63645d88b1163644588b116228dc,0x1046c89007c0f4458d91162445c89311622c4989d1b222c4588b12222c2388b11622913,0x218d522222c6a8d51163546a8d511622c6a8571aa3544888b08e2446a88b1aa35108,0x44891111622c6a88b116354458d511615c4588b0ae354458b911622c498d51aa35108,0x8a3544988b1aa3546a03d2222286e,0x127e350228b912624c6a88b1aa350210400741189a] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_156 : SafeN bank4 156 12 := OneRow.joinRows (book := book) (width := 11) safe5 156 [0x1246c8dd01a42cad9090040f863,0x923646c8dd01812cad9090041006e,0x46a8d51aa3546a8d51aa3546a8d51723546a8d51aa2746a8d51163546a88b0ca22908,0x8d51aa3546a8d51aa3546a8d51aa6cc5c80d1701345c84d17258c5c80327e390fd,0x11722e46a8b91701345c8b91722e45c8b917413c6a8b91722e45c8bb1a812c5c8d51723545c88b1701194a,0x22448888b1163544588b1aa2446a88b1aa3544888b0ca3545c89111624c6a8b91aa35113,0x288d512622c6a8d527e22858,0x93e0a2354498931aa22c6a89127c14879,0x136a2e45c8b91222e4458b91141486e,0x46a8d51aa5846a8d51aa3546a8d51aa3545c8e11720345c05517201c5c9ad12226908,0x11723545c8b91726dc5c8d51722e45c8b80aa2e45c8ba0ae2e45c8d51262e0f2,0x11aa3546a8d51aa3546a8d51aa244328d51aa3546d8d51aa3546a8d51223546a8d51161591e] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_168 : SafeN bank4 168 12 := OneRow.joinRows (book := book) (width := 11) safe5 168 [0x11722e45c8b91723545c8b91722e45c8b91722ec6a8b91aa2e46a8b91222e0f2,0x23546a0591aa3546a8d51163546a8d51aa3546a8d51aa1946a8d51223546a8d512219113,0x8d51aa3546a8d40b2354458651aa3546a8d51aa3546a8db1aa3546a8d51aa2446a8d512219129,0x23546a8d51aa3546a8d51aa3545c80d17016c5c84d17258c5c803114160e7,0x45c8b91aa2e45c05b1722e45c8b91723545c8b91722e45d8d51723545c8d51222e108,0x11722e4db8b91722e45c9b409a2e45d8b91722e4d88b80722e4458471722e82e8b91722e44588b1762e45488b1162ec5c8bb1166c1a2,0x22e45c8b91722e46a8b91722e4d88b91722e45c8b911416c5c8b91722e45c8bb1be3545c8d51723545c88b1723b96b,0x11722e45c8b91722e45c8b911416c5c8b91762e45c8b91aa2e45c8b91722ec6a8b91aa2e46a8b91222e14a,0x8b91723545c8b93622e4458571722e45c8b917017c5c8b91722ec5d8d5122350fd,0x8bb1762e82e8bb1722ec5d8b91aa2ec5d8b91722ec5d8911762e8d1,0x45c8b91722e45c8b91aa2e45c8b917013c5c8b91723545c8b91aa2e4238b91aa2e46d8b91222e134,0x45c8d51722e4dc8b91aa2e45c8b91722e45c8b91762e0b0] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_180 : SafeN bank4 180 12 := OneRow.joinRows (book := book) (width := 11) safe5 180 [0x23546a8d51aa354778d511615c6a8d51aa350308d51aa36c6a8d512219c6a8d517224113,0x45c8b91aa2e45c9b11723545c8b91722e45c8d51722e0318b91722ec5c8d51723545c89117236934,0x23546a8d52c23546a8d51aa3546a8d51aa3545c8e11723cc5c06317201c5c9ad12229913,0x11722e45c9a31722e45c8911722ec5c8b91722e45c8911721cc5d8b91722e45d8b90e62ec5c8bb1222ec5c8bb12619976,0x11aa24c498931aa3545c88b1aa24c5c89312624c6a8b9172350c6,0x112624c6a8931262ecd18d51263545c9111aa24c5c89312624c6a8b9172350f2,0x46a8b91aa2e45c8d51723545c8b91722e46a8931723545c8d5172248dc,0x22283606a0d222c4588b11615c4588a0ce22c458d511622c4588b1141944588b11622913,0x11141d4458920e41c44588b12622c4506f1222e44588b17222c458931263645c88b1141944588b1262714a,0xf622c6a07911622c458d51162283b88b1aa3544588b11622c6a88b1aa22c45979116354458d31aa3514a,0x22283f88b1163503e8d511622c4588b0e622c458d511615c4588a0ee3546a88b1141bc5c88b0e622c4588b2da22c4588b11419997,0x20c6a07d1aa228388b914a22c499791242008f] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_192 : SafeN bank4 192 12 := OneRow.joinRows (book := book) (width := 11) safe5 192 [0x44989311624c6a0851aa350418b91a81e0398b902c1a0b0,0x3f8b91a81e8438b902c1b4498e500a24884,0x88a11622c458931aa22c458931161cc6a88b1aa22c458b91723544588a1122e46a88b1162e44988b11622955,0x8b811a3645c8b91b22445c8b91222e46c8b91223646e8dd116034458091163944508911660129,0x8d51a823c6a80f01a0240308b0d639079,0x8901222444889112224448891122244dd9bb1161ac459531165bc4596d1161a8fd,0x46c87f01e46caa80702e1f858,0x2446a80f01a0240380302e01063,0x89012624448891122244488911222446e8dd1162c4458091165bc459811141b8fd,0x8d91b22446c8dd1ba034049093781c879,0x11b0248468dd01a024848b11601d06e,0x23546a8d51aa3546a8d51222445c80f1720145c8091725bc5c86b114250e7] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_204 : SafeN bank4 204 12 := OneRow.joinRows (book := book) (width := 11) safe5 204 [0x23546a8d51aa3546a8d51222445c80f1724545c9751725bc5c9151165b0e7,0x8d51aa3546a8d51aa3546a8d412c2445c80f1720145c8091725bc5c86a0fe5b0fd,0x11aa3546a8d51aa3546a8d51222445c80f1720145c0991725bc5c86b1165b0f2,0x23546a8d51aa3546a8d51aa3546a8d51a82546a8b91aa3546a88b1aa3545c88b11624913,0x258478dd01a024848b116021863,0x8b91722e45c8b91723545c8b91702645c8bb0e622c6a88b176354458bb1aa228fd,0x44597213826c4588b1223644588b11622c6a88b11622c4588b116228dc,0x4f8d51ee354488b914a22c498931265c884,0x224c4988b126350508d413e354498b902c2688f,0x12e2354488b902e5cc498931222486e,0x222cb988b11624c6a88b12222c498d51163544588b1722e46a88b1723544588b17224c458b91262293f,0x11aa24c5c80f00a024b786a02a5c06e] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_216 : SafeN bank4 216 12 := OneRow.joinRows (book := book) (width := 11) safe5 216 [0x46a8d51aa3546a8d51aa3546a8d50ce3546a8d51aa354328d51aa240518d51aa3546a8d51aa3546a8d511622960,0x22e45c8b91722e45c8d51722e4318b91722e8528b91722e45c88a1322e45c8d511622913,0x45c8b91722e45c8b91722e45c8b90e63545c8471222ec6a8d5172240dc,0xab1b2240540a71163644589117222c4989d11624c6c8bb1162a46c8d91b222c458bb17222929,0xad1aa444458d51163546a8d51aa3544588b1722e46a88b1aa350d1,0x1122444450af1aa22c458d5126354458d511615c4588b0ae3544588b1522e4458c311622c498d51aa3514a,0x11aa24c6a0af1aa3546a0a71722286e,0x1122354498b912624c498d415e3546a0ac1562e09a,0xb11b22444588b116364458931b23544988b11622c6c88b11622c4988b1aa350fd,0x22ec6c8dd01a6fc2e0b30042a063,0x45d8931b23646c8dd0182d42e0b10042a884,0x11aa3505b8d51aa3546a8d51aa3546a8d51723546a88b1aa3546a8d51162e0f2] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_228 : SafeN bank4 228 12 := OneRow.joinRows (book := book) (width := 11) safe5 228 [0x23546a8d51aa3546a8d51aa24c5c80d1702e45c85d1700cc5c8031202d8e7,0x11aa2e46a8b91aa3545c8d41722e45c8b91722ec398d51722e45c8b91763505a8b91aa2e45c8d51702e94a,0x46a8931aa4fc6a8d517222858,0x8911aa354498931263549f8d51222e079,0x23546a8b91722445c88b1724f863,0x46a8b91aa2e46a8d51723547a8b91723545c8b90c62e45c8bb08e2e45c8d517224908,0x11aa3546a8d51aa3546a8d51aa3546a8d51aa19c6a8d51aa354488d51aa228f2,0x11aa3546a8d50ce3546a8d51aa2444a8d51aa3542b8d50ae3546a8d511615c6a8d50ce3546a8651aa244238d51aa3545c891122241a2,0x11aa3547a8d51aa3546a8d41723545c8b91aa1946a8d51ea3546a8d51ea2ecb38d51aa3546a8d51762e4398d51aa2e46a8b9116159a2,0x11722e45c8b91723545c8b91721cc5c8b91aa2e45c8d517211c5c8d5172240f2,0x23546a8b91aa3546a8d51aa3546a0b91723546a8d51722e0bb,0x46c8d9116244490bf1b22485e8d91263646088b11624c6c89313a2a4498d915224c4588b0e6364450651b224c4e89d1262498c] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_240 : SafeN bank4 240 12 := OneRow.joinRows (book := book) (width := 11) safe5 240 [0x8bb1263645d8931b234c498d51b23546a06b12624c6a8930ce3544989217a3544989313a24c498d512624955,0x224c6a8d912624c49890012364498d517634c6a06d12624c6a8930ce35449893124304498931262493f,0x8d91b031c488931b224c4e8d91243146c88b11624c6c8931b2228618d912622c4989d12624c4989313a27155,0x3245c88b12222c8888b17222c4588b1721cc6c8bb11622c6c88b12624c4588b11622913,0x45c8b91722e45c8b912630c5c8b91722e45c8bb17230c5c8b9126440628bb17230c498931762e4618931624d960,0x22e45c8b91722e45c8bb1862e45c8b91722e45d8b91722e44988b13a2ec5c8931262ec5c89313a4d93f,0x8b91722e45c8731722e4498c31722e45d8c31722e45c8b91722e4488b91222e8fd,0x8b91722e45c8b91722e45c8c317222c5c8b912622c5d8b91162e8d1,0x46c8d9116244490cd1b224c6c8921963644588b126364498d91262743989311622c6c88b0ae364498931264dc618931262718c,0x22e45c8b91722e4398b91162445d0cf1722e45c88b1162ec5c8b91721cc458b91762e44589d2f22e42b8731762296b,0x88b12222c458b935e22c4588b17222c5c8b911622cbc8bb11622c458b911622c4588b17622929,0x88b122244498911262444989138224c4589312222c2388b1162444589112224448847122244498c31862443985712224181] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_252 : SafeN bank4 252 12 := OneRow.joinRows (book := book) (width := 11) safe5 252 [0x224c5c89317224c489c112624c888931ca6bc5c0cf1b224c4989312624c4989312434113,0x8b917224c5c86317224c4989317224cbc8932f222c4589312624c4989313a2e45c89312432c498bb18624955,0x23546a8d41aa3546a8d51a834c6a88b1223546a8d51aa3542b85711622c6a8d51721cc398b91162e46a8571163516b,0x222c480d81ae22c4888b1162445d88b1163544588b1aa22c6a88b11624c4588b11624913,0x1c22486f8d91203706d88b1b222c488b911624c4e8d911622c548d91b222c4588b1162291e,0x45c8b917270c5c8b9172244498bb1722e45c8b91722ec2b8b91762e45c8b912215c238bb1722ec488bb1721c960,0x2364480e9114398728931b222c450e31b222c4584711622c4589317222c458bb17222913,0x44888b1b03b07588b1162445c88b11624c458931b222c6c8bb172228dc,0x8d90ce3607e0fb1243e4320f71b224c6c8661d4394498d91263644989d1b22486d0711b03d07989312624c9b8c31b224c4989c1e03b9ad,0x11aa24c480ff1aa3646a89312224c6c0d71a834c6c88b11624c498c312624c618d912624c498931262714a,0x8931b22e4498d9126364498b911624c458d512624c6c8b912624c49893126270fd,0x11b2364458d91263646c8922023645d8d91b22e46a8bb172360c6] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_264 : SafeN bank4 264 12 := OneRow.joinRows (book := book) (width := 11) safe5 264 [0x8d91b043085109126364490f81fc3dc6c0ec1ce24c6c1071263644901d386248821020ea3606c0d51b224c4989326e30c6c8931242f9ad,0x22ec6c8bb126244328931b224c6c89221e24c5c8921ba24c4589313a3544989312624c9b89312624c499371b22496b,0x11b22444889313a3644888a2263644888a222364488d82103ec48893172244488bb1722411e,0x4488d821a2e8850fd11622c6c88b13a2445c88b11624c458931b222c6c8bb17222908,0x88b122364491171b224c6c8d91244546c8d91b2360748d91b224c6a8bb172360fd,0x11aa3546a11b1aa3546a8d50ae354458911aa3546a8d511622c6a8d517222c6a8d50ae22c6a88b1384614a,0x222c4811d11622c4888b11622c458d511622c6a8d51162288c89311622c4589311622913,0x23646c125122248918d9126364491211b222c458931b224c6c89313a1cc4988b11447c6c88a23215c498931262744e89312627197,0x12d12222c4812a25222c4588b1162445c89311622c451271b222c4589311622c6c88b1144644988b11622955,0x23544989025e354498d50ca364498d91244a44912111622c498931863644989312624c4989d1b23613f,0x11b2364458911b2248688d91263646c8921963646c8931a63646c8d91b224c6a8bb1723611e,0x11b224c6c8d91a624c4912f1b224c4989003224c4912b1244888e8d423636449893124344498931863644989312624976] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_276 : SafeN bank4 276 12 := OneRow.joinRows (book := book) (width := 11) safe5 276 [0x8d5126354328d51263646a8931aa24c6c893126354490a71263546c8b91aa24c498d91264dc4989312627155,0x8d91b222c6c8d91262746c8931b2364491011b23645d8d91b22e46a8bb172360fd,0x224c6a893126354498d912443c498b91263544988b1262746a8931aa3645c893126364499371262493f,0x46c8931b2364498910ca24c6a8930ce24c6c89317224c6a8930ae248548d512635433893126274498d51b22e46a89312636449937126249b8,0x133122444458d51163544588b1163546a88b116228988d511622c4511912622c4588b11624929,0x4dc4588b1162e09a88b1162e44588a0ee22c458b91aa22c458d511622c4588b1165e113,0x1391aa44445891116354458d51aa3544588b1b22e44588b116228d1,0x46a89027a4444588b1aa3544588a2763544588b11622c4588b1aa350dc,0x135e22c4888b1aa22c4588b17222c4588b1723544585711622c2b88b116158f2,0x2354488911aa15c6a8911145046a8911aa15c4813f12222c488d5122244488911aa35113,0xa21431223544588b1aa22c2b88b17222c4588b1723544585711622c4e88b11615908,0x23546a8d51a851c6a8d51aa22c488d51aa3546a8d50ae22c6a8d51aa350e7] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_288 : SafeN bank4 288 12 := OneRow.joinRows (book := book) (width := 11) safe5 288 [0x11aa3546a1491aa3546a1431223546a8d51aa22c458d51aa3546a85717222c6a8d50ae22c6a88b13a5e14a,0x11aa3546a8d51aa3546a8d51aa3546a8d51a622c6a8d51aa5ac5c88b1aa350f2,0x23546a8d51aa3546a8571aa22c6a8d51aa3546a8d51aa350bb,0x46a8d51aa3546a1491a85109f8d51a85346a8d535e4446a8d51aa350a58b92223ec6a8d52f44dc6a9111be5e160,0x11aa3546a8d51aa3546a8d429e3546a8d51aa2e4888d51aa3546a8b912622c4e8d51aa3511e,0x11aa350a88d51aa354458911aa3546a8d51a84f46a8d51aa350c6,0x8d42a63546a8d51aa3546a8d51b22ec6a8d51aa3542b8b91aa2e45d8d51aa2e46a8571b23546a8570ae22c398571b236181,0x8d51aa3546a8d51ea3545c8d51aa3546a8d41a62e45c0cf1aa3546a8b91aa3542b8d51aa24cbc97911622955,0x46a8d51aa3546a8d51a854c6a8d51a85545c8b819e354498d51aa2e46a89322239108,0x4458d522222c6a8d5116354458d51aa3546a88b0ae22c6a88b0ce22c6a88b1aa35108,0x1120560ab88b116354458671163544589d1162e44588b126354458571aa350f2,0x44589122222c6a88b1aa35058] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_300 : SafeN bank4 300 12 := OneRow.joinRows (book := book) (width := 11) safe5 300 [0x5744815a2ae3544588b1163546a88b1163546a8d511615c458b911622c458d51aa35113,0x2be4f8ad1591aa444889112223546a9100f63546a8d52225e4888b92ba5ec028d51aa3511e,0x8d51222446a8571aa244451611aa2446a8571224fc48891122244488911aa350fd,0x2bc5746a8d5116354458571aa354458d51aa3546a88b0ae22c6a88b0ce22c6a88b1aa3511e,0x44589122222c6a13d1aa35058,0x45c8d51aa5e44588a1ae6bc458d511622884,0x23546a8d42c63546a8d51aa15c6a88b1223546a8d51aa22c458d51aa3546a85717222c6a8d50ae22c6a88b0ae1596b,0x16722222c6a1651aa22c4588b1161cc4588b1144c44588b11447c4588a18622c4588b11622929,0x2350b48931aa24c6a8651aa24c6a165116354498931244844989218a24c4989312624c4989d1aa3513f,0x134e24c6a8931aa24c4989134624c889111a858c498931245ac4989218a24c498931262491e,0x134e350b4893170598998931aa22c6a12418c5b09a,0x11162448888b1163544588b1163546a88b1163546a8d511615c458b911622c458d51aa3511e] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_312 : SafeN bank4 312 12 := OneRow.joinRows (book := book) (width := 11) safe5 312 [0x222c8888b1a85bc6a88b11622c4587311622c458d511615c4588a2623546a88b11449c5c88b0e622c4588b1162296b,0x1711a85bc458d51aa22c6a12922222879,0x93f1a85c4498b912624c6a88b1aa3509912c1905c8a5,0x22445c8b9172244488bb172244488913822e45d89112211c488b917224c4986717624113,0x11222e4488b91222e45c8913462ec6a153172244488902ea244489c11222445c891176244488931261994a,0x8b9116444458d5126354458b911624c5d8731aa22c488d511615c4588b0ae3546a89111611c5c89312222c458931aa35181,0x445911116350bb8d511622c4588b0e622c458d511615c4588a2763546a88b11438c5c88b0e622c4588b11622960,0x8931a85dc498d51aa354450e517222879,0x8922f22e46a13c1d22e04d,0x11aa3546a8931aa22c6a0eb1722286e,0x11b2364459971245ec6c8931b224c4e8d911622c498d91263644988b1161cc6c89313a22c4e89313a24c4989313a2707789313a361a2,0x2354498d5126354328d91263645d89338a24ce288b2ba24c498931243c4498922fa24c498d91b23613f] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_324 : SafeN bank4 324 12 := OneRow.joinRows (book := book) (width := 11) safe5 324 [0x449893126240c18b91262e4498932f224cbc18122224c4989312624c4917d1262e45c8931245f934,0x2354498931aa354450f322257063,0x614499791143d0c088b12635063,0x11aa3546a8d51aa3545c8931aa3546a8d51aa354321851aa3546a8d51aa194481831223546a865172354328930ce19976,0x46a8923163544989031224c6a8d5126354498d51265e0ab8d51aa24c4918717224c6189312624c4989312627160,0x449893126240c48d512624c6a893126354499782b23546a8931245fc5c89318624c4989312624c4917b1aa35160,0x1124634498d51aa354480fb1726586e,0x18b1263546a8931aa22c6a0fd17222879,0x8d5126354498d50ca354498d5126354499791163546a89312432c5c89318624c4989312624c4989d1aa35155,0x112624c6a8931aa24c4989134624c498d5126334888d428e3546a8931243445c89318624c498931262494a,0x23646c88b122248668d9126364491871b222c458931b224c6c89313a1cc4988b116364458571b224c4989326e30c6c89312627197,0x18f126240c48d512624c48893126354498e42b6350a48d51aa24c490cd17224c6189312624c498931aa35155] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_336 : SafeN bank4 336 12 := OneRow.joinRows (book := book) (width := 11) safe5 336 [0x18e31624c6a15d126350ab8d51162e079,0x893126354498d5126354498d51265e4458d51aa24c4910117224c6189312624c498931aa35129,0x11b2360ca9971243346c8931b2248bf8d92ba574498d832624c6c89203c5d44995c32021c6c9102aa364498931264dc61893124301a2,0x224c498d91263644989312006c498932ba248b59111a852c6c89312630c4989312624913,0x224c6a8931263544986712636449193126244498d51263944995d12465c6a8931aa3645c893126364499371262496b,0x4498d51263544989312268c498d5126394888d43323546a89312465c5c89318624c4989312624934,0x224c6a8931aa24c489a312624c498d5126394888d429a3546a89312464c5c89318624c498931262493f,0xc78d51262e46a15f126350ac8d432a2e084,0x224c6a8931b224c498d512619c498d9126244498d512615c4995d1aa24c6a86712624c4e8931aa3645c8931263644993712624997,0x112624c6a8931aa24c4989134624c498d5126334888d429e3546a89312443c5c89318624c498931262494a,0x445911116354498d511624c6a88b1163544585711622c2b8d51aa22c4511117222c6189311622c458931aa35160,0x88b22222c6a18d1aa22c4588b0e622c458d511615c4588a2c23546a88b11444c5c88b0e622c4588b11622955] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_348 : SafeN bank4 348 12 := OneRow.joinRows (book := book) (width := 11) safe5 348 [0x8931aa24c498d5126350bc893126244398d5126354498e51163546a8931244545c89318624c4989312624c4989d1aa35181,0x112624c6a8931aa24c4989134624c498d5126334888d42a23546a89312445c5c89318624c498931262494a,0x11b23644589112466c6c8930ae3644989d1b222c458931b224c328d912636c6c89311622c6c89311624c698931264dc4989313a271a2,0x44989312635449893126354498931262e46a8931246745c8d512624c4989312624908,0x23646a8d91b2364498dd126034458091263444919f126008bb,0x22ec6c8b91b23645c8d91b22e4498dd126034858091264244919b126600e7,0x8931aa24c498931aa24c6a8931262e46a89312467c5c8d51262e4498b9126248fd,0x23646c8b91b23645c8d91b22e4498dd126034858091263444919d126600e7,0x11b23646c8d91b23644980f1260340580912601c49803126058c6,0x46c8d91b23646c8d91b23644980f1260340580912601c49803126058dc,0x2240d088b1163644588b1163646a88b11622c4588b11624c4988b1140a8e7,0x1a512468c6c89111622c458d911622c4989d1b222c4588b11622c4988b116228fd] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_360 : SafeN bank4 360 12 := OneRow.joinRows (book := book) (width := 11) safe5 360 [0x1126360d38d912624c6c8931b224c4589311622c498931b23644989312624c4e8931264d91e,0x11b224c4989312469c6c8931b2248d48931b224c4589313a248d08d912624c4989313a24c6c8d912624c498931264d976,0x1ac35624448891122244c29851160344595b116424458e9114478d1,0x6bc6c8d51b2360d58d91b236449985126034ad95b126424498e9124488e7,0x1af1b06b46c98501a568d89091d049079,0x2240d9891122244488911222446e8dd1160344580911642445803114498e7,0x36a2e8d98dd01a42cad9090044a86e,0x1b51b23646c8dd0186dcad9090044b079,0x6ec6c8dd01a6fcc31b900437063,0x7046c8d837624c6c89312624c4880c37c6f44898712068c48803120378e7,0x6ec498d91b23646c8dd01870cc31a50043808f,0x4481c5122244488911222446e8dd1160344580911642445803114388dc] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_372 : SafeN bank4 372 12 := OneRow.joinRows (book := book) (width := 11) safe5 372 [0x11b22e8e28dd1621e4049090043986e,0x46c9c9396724e398d2583a058,0x8dd01a42c859090043b04d,0x11b23646c8d91b2364498dd1260348880912642449803124340c6,0x46c8d8392244491c71b224c6c8921961944588b126364498d91262742389311622c6c88b0ae364498931264dc618931262718c,0x72c6c8d91b2364498dd1260348580912642449803124718bb,0x72c6c8dd01a428e690900472063,0x11b23646a8d91b2364498dd12603445809126344491cf126008c6,0xee89317224c481a7126364491db126240ec8d912475c491d512474c6a1d11b224c498931264244989312624c498931264d98c,0x3c23646a8d83be3646c8d91b2364499cd126034c3987124754498f1124408f2,0x1bb17478c6c8dd01a42cc31d700441079,0x22ec6c8d51b23646c8d91b2364499d3126034e89cf12476c49803124418e7] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_384 : SafeN bank4 384 12 := OneRow.joinRows (book := book) (width := 11) safe5 384 [0x7946c90b1ba0340490900442063,0x11762ec5d8bb1b22e8dd8d43962ec6c80d1b242c6c1e63ba58c6c8031b0428f2,0x72c6c8dd01a428f490900443063,0x46a8931b2354498931262e4498d9126244238d91246e44988b1aa15c6c89312624c4989312624c498931264d960,0x11b23646c8d91b2364499d3126034889cf1246a449803124438c6,0x8903ca244488911222446e8dd1160344580911642445803114448d1,0x4488d43d2360f31cd1163544588b1147ac6c88b11622c4589311622c4989312622908,0x11b23646c8d91b2364498dd1260348880912642449803124458c6,0x22448888b1163544588b1163546a88b11622c4588b11622c498d5116228e7,0x1126364498931b224c6a89311624c458d512624c6a89312624c49893126354498571aa3511e,0x4498931aa24c6c89235224c6a89311624c4e893222354498931aa24c4989312624c498d51aa35134,0x224c5c8931262e4498b9126244238d91262e44988b1aa15c6c89317224c4989312624c498931b24d93f] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_396 : SafeN bank4 396 12 := OneRow.joinRows (book := book) (width := 11) safe5 396 [0x46a8931b2354498b91262e4498d9126244238d51242cc4988b1aa15c6a8931263544989317224c4989312624c6a8b91aa3518c,0x11aa3546a8d51aa2445c8e11720345c98917201c5c8e91147b0c6,0x23546a1ef1aa3546a8d51aa65c5c8e11720345c84d17201c5c8e9222390e7,0x8d51aa350f78d51aa3546a8d51aa3546a8d51a86b45c8e11720345c1f117201c5c9ac2ce39129,0x46a8d51aa3546a1f31aa3546a8932f21946a8d51aa3546a8d5126274238d51aa350f68d51165e42b8d51aa24c4e8931262498c,0x23546a8d51aa3645c8e11720345c98917201c5c8e91247c8bb,0x11722e45c8ba06e2e45c8b83f62e45d1f91aa2e45c8b83ee2e45c8d43ea3545c8b912624c5c8d51262494a,0x9d51b23646c8d932e364499851260348895b126424498e91245a8d1,0x23546a8d51aa3645c8fd1720345c85d1707dc5c8e9126390bb,0x11aa3546a8d51aa3645c9d91720345c9d71707ec5c8e9126390c6,0x11aa3546a8d51aa350f78d51aa7545c80d1721345c1fd17258c5c8e934e390f2,0x11722e45c8d51722e45c8b91722e45d8471aa2e45c8b91723542b8d51722e4498931722ec5c8d51262494a] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_408 : SafeN bank4 408 12 := OneRow.joinRows (book := book) (width := 11) safe5 408 [0x11722e46a8b91707f45c8b91722e45c8b91747fc6a8b91707c45c8ba3622e46a8b91aa2e4458b91385b14a,0x46a8d51aa3546a8d51aa2445c80f1720345c80917201c5c803114800dc,0x11aa3546a8d51aa3546a8d51aa2445c80f1720345c20317201c5c9ad116058f2,0x11aa3546a8d51aa3546a8d51aa3546a8d51723546a8d51a88046a8d51163546a8d51aa354458571aa2294a,0x8d51aa3546a8d51aa3546a8d51aa6cc5c80d1708145c84d17258c5c80327e390fd,0x45c8b91722e46a8b91722e9038d51722e1018b917622c5c8d51723545c88b17227108,0x11722e46a8b91708145c8b91722e45c8b917413c6a8b91722e45c8bb1a86dc5c8d51723545c88b1705c94a,0x46a8d5126354498d50ca24c6a8d517222c6a89317224c6189312624c6a8b917235108,0x8931263544989312268c498d51724446a1631262e4498c312624c498d51722e0fd,0x11b23646c8d51b2364498dd1260348880912601c49803126058c6,0x8d91b23646c8d51b2364498dd1260348880912601c49803126058d1,0x8d51aa3546a8d51aa2445c80f1720345c80917201c5c803114820d1] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_420 : SafeN bank4 420 12 := OneRow.joinRows (book := book) (width := 11) safe5 420 [0x23546a8d51aa3546a8d51aa2445c80f1720345c20b17201c5c9ad116058e7,0x46a8d51aa3546a8d51aa3546a8d51a88246a8d511611c6a8d51aa3545c8d51162e108,0x8b91722e45c8b91aa2e45c20b1722e9068b91722ec3988b1aa228d1,0x8d51aa3546a8d51aa3546a8d5172354458d51aa3546a88b1aa2e0d1,0x45c8b91722e46a8b91722ec398b91722e45d88b1723545c8d5172228dc,0x22e45c8b91723545c8b91761cc6a8b91722e45d88b1723545c8d5172228e7,0x45c8b91722e45c8b912630c318bb1862e45c8b91722e4498c308e2ec5c8b917222c398d91762e4498931762e160,0x23546a8d44223546a8d51aa2947a20f1223546a8d51aa3542b85711622c6a8d51721cc6a8b91162e46a8571163516b,0x85c4821514a2e1098d511622c488bb1163546a88b1163546a8d51162e44588b11635113,0x11aa3546a8d51aa3545c8630e62e4498d51aa3546a8b91ea3510d8d51aa3545c8631aa2410c891172354328b91aa19176,0x8d512487c6a893120874498d51aa24c48995126354528d514a351098d517224c6189317224c6189312624c4989312627181,0x8d51aa351108d51aa3544986643a3546a8d51aa19c6a8d512619cca8d51aa19c6a8d44288446a8d51aa2e46189312624981] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_432 : SafeN bank4 432 12 := OneRow.joinRows (book := book) (width := 11) safe5 432 [0x46a8d51aa354338d51aa351118d51aa22c2b8d51aa3546a8d51aa3545c8d51222e108,0x46a8d51aa3546a2211a887c6a8d51aa354338d51723510b8d51aa3546a2131aa2e108,0x22e45c8b91722e45c8bb1862e45c8b91722e45d8b91722e44988b13a2ec5c8931262ec5c89313a4d93f,0x46c8d844a244491c71b224c6c89230e1944588b126364498d91262742389311622c6c88b0ae364498931264dc618931262718c,0x11aa3546a2291aa3546a2271223546a8d51aa22c458d51aa3546a85717222c6a8d50ae22c6a88b13a5e14a,0x8b44822a2ae3544588b1163546a88b1163546a8d51165e4458b911622c458d51aa35113,0x46a8d51aa3546a2311aa3546a8932f21946a8d51aa3546a8d5126274238d51aa351178d51165e42b8d51aa24c4e8931262498c,0x11aa3546a8d51aa3546a8d51aa3546a8d51723546a8d51a88cc6a8d51163546a8d51aa354459791aa2294a,0x22e45c8b846a2e45c8b91762e45c8b91722e45d8b908e2ec5c8b9172244488471762e4488911762e4238930ce1996b,0x8dc4989031224c4989046a24c498d51248c1158d44523546a89312471c5c89318624c498931262493f,0x8d8c5893172351168931a855c6a2251708e08f,0x72c6c8dd01a4291d90900489063] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_444 : SafeN bank4 444 12 := OneRow.joinRows (book := book) (width := 11) safe5 444 [0x11aa3546a8d51aa2445c8e11720345c84d17201c5c8f11148b8c6,0x23546a8d51aa3645c8e11720345c84d17201c5c8f11248c0bb,0x46a8d51aa3546a8d51aa2445c80f1720345c80917201c5c8031148c8dc,0x23546a8d51aa3546a8d51a872c5c80d17202c5c23d17258c5c80246c880e7,0x11aa3546a8d51aa2445c80f1720345c80917201c5c803114888c6,0x22e45c8d51722e11e8b91722e45c8ba4823545c8b91722e91d8b91aa2e46a8b847c8e113,0x11aa3546a2431aa3546a8d50ae354458911aa3546a8d511622c6a8d51aa3542b8b91163546a8571163545c88b0ae15976,0x88b1224444588b1aa22c4588b1aa3544588b1aa3546a88b0ae22c5c88b11622c6a8b91aa35129,0x11722e45c2451722e45c89108e2e4238bb1722e45c8b91722ec5c8471762e45c8b9122244238bb172244488bb17211c5d8930ce199a2,0x924498d512624c4889312624122893126354491f3222351218d51aa24c4924717224c6189312624c498931722e16b,0x9246a893172354458931aa22c6a1c91709288f,0x22ec6c8d51b23646c8d91b2364498dd1260348580912642449803124330e7] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_456 : SafeN bank4 456 12 := OneRow.joinRows (book := book) (width := 11) safe5 456 [0x46a8d51aa3546a8d51aa3645c8e11720345c84d17201c5c8f1126390dc,0x24d1b23646c8d91b2364498dd1260348580912642449803124918d1,0x8d51a89345d80d01493cb180231c92079,0x1278b91162e45c1cd1162e11f8b911492884,0x46a8d51aa3546a8671aa3546a8930ce1946a8d51aa3546a8d51aa24c338731aa3546a8d511615c6a8d51aa2e4618931262498c,0x224c6a893126354498d512624c5c8d5126248e78b91aa24c5c893126248e7,0x45c8b91722e46a8b91723545c8b91722e45c88b1723545c8d5172228dc,0x224c5c893126244498b912630c498904a6364498b91247dc499111a89446c89317224c4989312624c498931b24d96b,0x23546a8d51aa3547a8d51762e46a8d51ea3d12b8d51aa2ec5c8d51aa3546a25117219cd18d51aa2ec6a8b935c9516b,0x11722e45c8b91722e4498c31722ec618c11722e45c8b91763045c8b917224c5c1f717668c698931262ec5c89317219976,0x11722e45c8b912218c5c8bb1722e45c8631722e4488b83f22ec5c8b91722ec4825317219c618911222ec5c89117219176,0x45c8b91722e45c8b912630c5c8bb1863045c8b91722e45d8c31822e45c8931707ec5d9a31a495c5c8931262ec5c8931721998c] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_468 : SafeN bank4 468 12 := OneRow.joinRows (book := book) (width := 11) safe5 468 [0x1126364498931b224c6c8924be24c4825d1b224c888924b624c888d44b23644989312624c498931264d94a,0x13aa3646c8d932e364499cd1260348898712496c498e9124640c6,0x11b23646c8d91b2364499d3126034889cf12497c49803124648c6,0x11749346c8dd01a429309090046506e,0x4498931aa24c6c8924be24c489a31aa24c888924ca24c888d44c6354498931aa24c4989312624c498d51aa35160,0x46c8d91b23646c8bb1b2364498fd1260348880912499449927124658dc,0x8b91722e45c8b849c8f45c8bb1722e45c8bb3463545c8b91722e45d2611723545c8d517099929,0x4498d912624c6a8931b224c488731aa24c888931163542b8d512624c6a8931262e44989312624c498d51aa35160,0x45c8b91722e1348b91722e45d8731722e45c8d51722ec318911aa240dc,0x8d51aa3546a8d51aa2445c80f17248c5c2691722845c9ad116280d1,0x4482671162e11f88b116229358d511622c458d51162745c88b11624c4589d1aa22908,0x23546a8d51aa3546a8d51aa15c6a8d51aa3546a8d51aa3546a893116228e7] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_480 : SafeN bank4 480 12 := OneRow.joinRows (book := book) (width := 11) safe5 480 [0x11762ec5d8b91723545d8d91522e4458b91762ec4588b1761c8c6,0x8b917218c5c9a31722e45c88a4822e45d8b91722e45c87317222c5c2071762e4398b91722ec451eb1762e43988b1162ec5c8bb1149a9ad,0x22ec5c8bb1762ec5c8bb1762ec6c8a917622c5d8b91762ec5c8bb116228e7,0x22e45c8b91722e45c8d51722e45c8731722e45c8b91722e45c8d517222c5c8d51709b45c8d51722293f,0x8b91722e45c8b91722e45c8b91722e4458b91aa2e43388b172228d1,0x22e45c8b91722e46a8b91722ec398b91722e45d88b1723545c8d5172228e7,0x8b91722e45c8d51722e45d8731aa2e45c8b91722ec6a88b1723545c8d51162e0fd,0x45c8b91722e46a8b91723545c8b91722e46a88b1aa2e45c8d5172228dc,0x8d51aa3546a8d50ce3546a8d512619c328d51aa3546a8d51aa24c338471aa3546a8d511615c6a8d51aa2e46189312624981,0x45d8931b22ec498d91a624c6a8d91263546a09d126354498671aa24c6a893126274498931aa24934,0x45c8b91722e45c8b917630c5c8b91722e45c8931862e45d8b91722e44988b13a2ec5c8931262ec5c8bb1264d960,0x45c8b91722e45c87317222c488ba4de2e45c8b91721cc5c88b1162ec5c8b91721cc458b91762e45d88b0e62ec5c8731762298c] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_492 : SafeN bank4 492 12 := OneRow.joinRows (book := book) (width := 11) safe5 492 [0x11262e4498b91262e44989312224c499113b62e1378d912624c4989312624c5d8bb1762491e,0x45c8b91262e4318b912624c498b91262e44997911622c4989312624c4989d1762ec5c8b917624c498bb18624960,0x2354498d522222c458d51aa22c488471aa22c6a8571aa22c458d51262e44988b1aa35113,0x23546a8d51aa354328d512224c6a8d51aa3546a1631aa244888d51aa3546a8b912236c6a8d50ca2446a8b91221916b,0x46a8d50ca3546a8d51aa354328d512224c6a8d51aa3546a8d51aa350dc,0x46a8d51aa3546a8f51aa2e46a8d51aa3546a8d51722e1378d51aa3545c8d51aa15c5c8b91aa3545c97912222960,0x23546a8d51aa3546a8d51aa3546a8d51aa2e45c26f1aa24c6a8d51723545c8b917244113,0x112224c488911aa244889111223546a8911223546a8d51221945c8911222446a8b91aa3511e,0x45c8d51aa5e4488913b622c5c8d512222884,0x224c6a8931aa24c4989134624c498d5126394888d42c63546a8931243445c89318624c498931262493f,0x1116444458d44e23544588b1163546a89117222c458d511615c4888b08e3546a88b17222c3989111622c4888b1722e176,0x8931a89c4498d51263546a88b17222879] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_504 : SafeN bank4 504 12 := OneRow.joinRows (book := book) (width := 11) safe5 504 [0x46a8d5126354488d517222858,0x11b2364459b31263bc6c8931b224c4e8d911622c498d91263644989d1b224c4588b0e63644989d11624c4e89312624c4e89313a361a2,0x2354498d5126354328d9126364498d917624ce288b32e24c4989312624ca1893126364498931b23613f,0x224c498931209cc5c89317224c5c8931265e4ed93f12624c4989312624ca18931762ec5c8b91762493f,0x46a8931263546a89127e65858,0x13a8d512276c4589317235058,0x11aa3546a8d51aa3546a8651aa1945c8931aa3546a8d51aa354322751aa3546a8d51aa241398911aa354328b91aa1945c8930ce199a2,0x8d51249e46a8931209dc498d51aa24c6a8d5126354498d51265e4488d51aa24c5c89318624c4989312624c4989d1722e181,0x4498931262413b8d512624c6a8931aa24c498d51223546a89317224c6189312624c498931263bc5c8b91aa35160,0x22493d8931aa3546a8931726c863,0x9e46a8d5126354488d517222863,0x4fa24c482771aa24c498d51aa24c5c893126354498e5122354328d51aa24c5c89318624c4989312624c5c8b91aa35176] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_516 : SafeN bank4 516 12 := OneRow.joinRows (book := book) (width := 11) safe5 516 [0x4f89e46a8d512224c6a8911aa2e06e,0x893126354498d5126354498d5126354488d51aa24c5c89318624c4989312624c5c8b91aa35129,0x8931aa24c498d51aa364499571262e4498d5126354498d51b22e46c89326e248fd,0x4498d5126354498931aa354498b91263549f8d44fe3546a89317224c6189312624c498931722e134,0x224c6a8931263546a89312224c498931aa3546a89312655c5c89318624c6a8931722e113,0x9f46a8d512224c6a8911aa2e063,0x112624c6a89312624c6a8d5126244498931aa3546a89312655c5c89318624c6a8931722e11e,0x1116444458d51263544588b1aa24c6a88b1163544585712222c328d51aa22c5c88b18624c4588b12224c5c8b91aa35176,0x222c8888b1a89ec6a88b1163546a89117222c458d511615c4888b08e3546a88b17222c3989111622c4888b1722e16b,0x11aa24c498d5126354498d5126354498d51223546a89317224c6189312624c498931262745c8b91aa3514a,0x112624c6a8931aa24c498d51aa24c5c893126354488d50ca3546a89317224c6189312624c498931722e14a,0x23646c93f12224c6c89313a364499431b222c458931b224c4e8d9126364459431b224c4e88b12622c4989d12624c4989312627197] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_528 : SafeN bank4 528 12 := OneRow.joinRows (book := book) (width := 11) safe5 528 [0x4498b91262e45c89312624c8889327e24ca189312624c498931262ec4989312636908,0x235449890502354498d50ca364498d91263644903d1222444989312624c618d912624c49893126274498931b23616b,0x46c8931b224c492811b224c498d91aa24c5c8931240fc488d50ca3644989312624c618d912624c4989312624960,0x50624c8888b1aa22c6a88b11622c6a8d51223546a891116244238d51163542b8d51221944588b1262444588b12224c5c8b91aa351a2,0x8d51aa3546a8d51aa3546a8d51aa3546a8651263546a8d51aa2e488893222368fd,0xa1c8888b1a8a146a88b11622c6a8d51222e44588b1aa22c2b88b11611c4588b11622ca189111622c4888b1722e16b,0x2351448931aa24c6a8651aa24c6a8931a8a14498d51163544989312624ca189312624c498931262745c8b91aa3516b,0x134e24c6a8931aa24c498d51aa24c5c89322224c6a9111aa1944989312624ca189312624c498931722e14a,0x9a651235143283126354458d527ca2879,0x88b22222c6a28d1aa22c4588b1aa354488b911622c458d511615c4888b08e3546a88b17222c3989111622c4888b1722e181,0xa3c6a28d126354488d51aa354458d527e2288f,0x93e51e354498931aa2446a28327ca4079] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_540 : SafeN bank4 540 12 := OneRow.joinRows (book := book) (width := 11) safe5 540 [0x8d5126354498d50ca354498d5126354498d51223546a89317224c6189312624c498931262745c8b91aa35155,0x112624c6a8931aa24c498d51aa24c5c893126354488d50ca3546a89317224c6189312624c498931722e14a,0x224c498d9126364498931b224c4989112624cae8911aa1946c89312624c498c312624c498931262493f,0x4498d512624c6a893126354498b91aa24c5c8d51262e4498b9126248dc,0x46a8d51aa5846a8d51aa3546a8d51aa3545c8e11720345c29317201c5c9ad12226908,0x11aa3546a8d51aa3645c8e11720345c84d17201c5c8e9126390c6,0x8b91723545c8b93622e45c8b91722e45c8d51722e1498b91722ec5c8d51723545c89117236929,0x4d38d51aa354498e1018a54039ac040a1884,0x136a2e45c2951222e4458b9114a286e,0x22e45c8d51722e4d88b91722e45c8b91723545c8b91722ec6a8b91aa2e46a8b91222e113,0x136a2e45c8b91222e4458b9120a406e,0xa5c498d5126244498931aa24c5c893126354488d50ca3546a89317224c6189312624c498931722e13f] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_552 : SafeN bank4 552 12 := OneRow.joinRows (book := book) (width := 11) safe5 552 [0xa5c6a891126354488d5170a6063,0x23545d80d014a6cb1802048a5863,0xa6c5c8b91222e4458b9120a6063,0x22e45c8b91723545c8b91761cc6a8b91722e45c88b1723545c8d5172228e7,0x11aa3546a29d1aa3546a8d50ae354458911aa3546a8d511622c6a8d51aa3542b8b91163546a8571163545c88b0ae15976,0x88b1224444588b1aa22c4588b1aa3544588b1aa3546a88b0ae22c5c88b11622c6a8b91aa35129,0x53e24c6a893126244498931749146a893126354498db2223514e8d51aa24c498db17224c4989312624c5c8b91aa35176,0x29f1aa2e45c8d511624c6a88b1aa24079,0x46a8d51aa3546a8d51aa3645c8e11723cc5c84d17201c5c8f1126390dc,0x8d51aa2446a80d014a84b180253c9f079,0x1508b91722e45c8911722e45c88b17224084,0x11262e44989317224c5c8b9122364498b9126354498b912624c498931b24d8f2] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_564 : SafeN bank4 564 12 := OneRow.joinRows (book := book) (width := 11) safe5 564 [0x8d51aa3546a8d51a8a8c6a8d51aa3546a8d51aa194499af1aa3546a8d51726bc5c8bb3b63b929,0x89317224c5c8931722e45c8911262e4498b912636cd78d512624c498931262e44989317219929,0x11222e4488911222e4488bb1222ec488931262445c8911223545c8911723d0f2,0x224c5c893126244498b917224c4889317224cd78d454624c5c89312624c5c89317219913,0x8931263546c8932ae24c5d9a31aa24c499111aa3544989312624c498d51aa350fd,0xa814d8b91722445c91117224063,0x4489111162e44588b116229358d511622c458d511636c5c88b11624c4589d1aa22908,0x8b91722e45c8b91722ec5c8d51722e45d8b91162e45d8b91763545c88b1761c8fd,0x11722e45c8b91aa2e45c8bb0e63545c8b91722e46a88b1723545c8d51162e0f2,0x11aa3546a8d51aa19c6a8d51aa24c338651aa3546a8d51aa354498671aa3546a8d51aa22c2b8d51aa3545c89312624976,0x8d51aa3546a8f51aa3546a8651aa2e45c8d51aa3546a8d51aa1945d8d51aa3546a8d51763045c8d51aa2e46a8b917219181,0x8b91722e45c8d51722e4318b9174a945c8b91aa248a5] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_576 : SafeN bank4 576 12 := OneRow.joinRows (book := book) (width := 11) safe5 576 [0x23546a8d50ca3546a8651aa3546a8910ca15c6a8651aa3546a8d51aa2444a8d51aa354328d51aa244238d51aa3545c89112224197,0x11722e45c8631722e45c86312218c5c8bb0c615c5c8b91722e44520b1722e9538b91722e45d8911762e4328911222ec5c8bb122119a2,0x45c8b91722e45c8b91aa2e45c8b912218c5c8b917611c5c8b91aa248dc,0x23546a8d45563546a2a91aa3546a8910ce3546a8651aa3546a8d51aa244338d51aa3542b8d51aa244238d51aa3545c89112224197,0x46a8d50ce3546a8d50ca354488d51aa3546a8651aa354482a91aa3546a8d51aa24908,0x11aa3546a8d51aa1946a8b91aa354328d5120aac6a8d51aa248c6,0x45c8d51722e45c8631722e45c8b90c62e45c8b9174ab45c8b91aa248dc,0x22e45c8b91722e4488631722ec5c8b917218c5c8b9174abc5c8b91aa248e7,0x45c8b91722e45c8b9170a9c5c8b91721cc6a8b913a248b0,0x11722e45c2af1722e45c89055a2e45d8b91722e45c8b91148345c8bb1722e45c8bb1222ec5c8471222445d8b917624176,0x22ec5d8bb1722e45d8bb1722e45d8b91762ec5c8bb176240bb,0x22e45c8b91722e45c8b91722e4238b9172241528b91722e46a8b913a248e7] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_588 : SafeN bank4 588 12 := OneRow.joinRows (book := book) (width := 11) safe5 588 [0x22e45c8d51722e45c8d51722e45c8b91222e46a8b91722e0bb,0x8b91723545c8b91723545c8d51722e45c8d51722e45c8b91222e45c8bb1aa2e45c8d517211c5c8d517224155,0x45c8b91722e46a8b917218c5c8b917611c5c8b91aa248b0,0x8b91722e45c8d51723545c8b91723545c8b91722ec6a8b91aa2e46a8b91222e0fd,0x1126244488b9122354498911222446a8b9122244498d5122190c6,0x112235448891172354488d5122354488d51aa2446a8d5122354488671aa240f2,0x8931222446a8931162446a8911b62e448891126354488651aa350d1,0x46a8d51aa3546a8d51aa3546a8d51aa3546a8db1aa3546a8d51aa2446a8d512219108,0x8911aa2446a88b1aa2446a8911aa3546a8d5122194488d512219c6a8911aa350fd,0x23546a8d51aa3546a8d51aa3546a8651aa2446a8d51aa3546a8911b6350e7,0x8b91722e45c8b91aa3545c8b91721cc5c8b91aa2e45c8d517211c5c8d5172240fd,0x23544989256a22c5c2b31aa3544589108e3544589108e3544588b120ac44589111622913] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_600 : SafeN bank4 600 12 := OneRow.joinRows (book := book) (width := 11) safe5 600 [0x2244488bb1262446a8911162445c8911222445c8d5122190bb,0x46a8571aa3515b8d51aa3546a8571aa244498d51aa3546a891114ac46a8d51723545c891172354328570922446a8911221198c,0x1122244452b9122364498d5120acc488d51221945c8911222445c8d5122190f2,0x8d51aa3546a8d50ca15c482b91263546a8d51aa3515b8d5120ad46a8d51723545c8911b62e46a86512235155,0x23546a8651aa3546a8d51aa15c488931aa3546a8d51aa354488d5126350e7,0x46a8d51aa3546a8d51aa3546a8671aa3546a8d51aa1946a8d512211c6a8d51aa3546a8b91aa22934,0x1122244498911222446a8911262446a8d51aa244488d5122354488b912224448847122354488911221194a,0x4488931aa244459a31222ec49891122354488671222446a8b9122244498d512219108,0x11222295d89312222c4888b346354488931222446a8d51222446a8d51aa2e4488911223511e,0x22444888a5762445d8d51aa2446a8911aa354488d51aa2446a8d5122354488671aa24113,0x8d91b2244498931b6364498d912636c3289112624c6c8931b224c4e8d9126244488631b2244238650923644989312624c6d8931b6249ad,0x224c4589312224c6a8d517224c488d456e354488d517224c5c89312624c4989312636913] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_612 : SafeN bank4 612 12 := OneRow.joinRows (book := book) (width := 11) safe5 612 [0x46c8d912224c498db1b224c2b8d912636c3289112624c6c8931b224c4e8d9126244488631b2244238650923644989312624c6d8931b6249b8,0x11162444889312224c4889312224c4888b08e22c4988b0ae24c459a31162444889112234c4889108e2444889112211976,0x23546a89312211c6a8d51aa24c5d89312635448893126248bb,0x8d51aa1946a8d51aa3546a8d51162546a8d51aa15c6a8571aa2295d8d51aa3542b8d51aa22cd18d51aa3545c88b11622981,0x23546a8d50ca3546a8651aa3546a8910ca15c6a8651aa3546a8d51aa2444a8d51aa354328d51aa244238d51aa3545c89112224197,0x8931aa22c498931262ec498bb0ca354498d5126354488d50ae354488d517224c5c89312624c4989312636955,0x46a893124af95e8d51aa22c488471aa22c6a85712622c458931162444588b1aa35108,0x2244498911aa22c4589117224448891172354488651222446d891122190e7,0x11aa3546a2c31aa3546a2c11223546a8d51aa22c458d51aa3546a85717222c6a8d50ae22c6a88b13a5e14a,0x1122244452c5126351602bd1223544886517224448891172354488651222446d8911221911e,0x8d51aa3546a89058a24c6a8d51aa3546a2c31aa2415f8d51aa3546a8b912236c6a8d50ca2446a8911b65e155,0x11aa354328d51aa354488931aa3546a8d5122354498d51aa350c6] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_624 : SafeN bank4 624 12 := OneRow.joinRows (book := book) (width := 11) safe5 624 [0xb24482c71163544588b1163546a88b1163546a8d511611c458b911622c458d51aa35113,0x44888a59624c4888b3463544889258e2446a8d51222446a8d51aa244bc8b9122244488d51aa35134,0x1122244452cb1aa354488d45923546a8911aa3546a8d5122194488d512219c6a8911aa3511e,0x8d51aa351688d51a8b3c6a8d51aa244238571a8b346a8d51aa3546a8912923546a8d508e244238471aa3544889112224181,0x23546a8d51aa3546a8d51aa354498571aa351668d511615c6a8d51aa3546a8911b635113,0x11aa3546a2d31aa3546a8931b611c6a8d51aa3546a8d51265246a8d51aa36c6a2cf1aa244bc8651aa3544989312624976,0x11aa3546a8d51a8b4c6a88b0ae3546a8d51aa3546a2d11aa244328d51aa3546a8d51223691e,0x11aa3546a8d51b63546a8d51aa24c4e8d51aa3546a8d51aa24c6a8d51aa350f2,0x11aa3546a8651aa354328d51aa354488650ae354328d51aa3546a8d51222546a8d51aa1946a8d50ca244238d51aa3545c891122241a2,0x11aa3546a8d51aa3546a8d51aa244328d51aa3546d8d51aa3546a8d51223546a8d51161591e,0x8d51a81646a8d51aa15c6a8d51163546a8d51aa3546a8d51aa354328d51aa2446a8d51aa3546a8912f235155,0x23546a8d51aa3542b8d51723546a8d51aa3546a8651aa2446a8d51aa3546a8911b635113] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_636 : SafeN bank4 636 12 := OneRow.joinRows (book := book) (width := 11) safe5 636 [0x8d91b2244498931b6364498d912224c498d91263644989d1b224c488910c6364498db12236c4989312624c6d8931b636181,0x89311624c6a8931708d46a893126354499491223546a89317224c4989312624c498db1aa35129,0xb544989112624c5d2351aa24c498d5126369638d45863546a89312636c5c89312624c498931aa3513f,0x5aa2e45c8d459224c6a88b1aa2406e,0x4482d51aa22c6a88b11622c6a88b0ae22c452cb1aa22c458d51141644588b3463546a88b17222c4588b11622960,0x8931aa22c498931262ec328d5126354498d51263544989d1223546a89317224c4989312624c498db1aa35155,0x11aa3546a8d51aa2445c8e11723cc5c84d17201c5c8f1114b58c6,0x23546a8d51aa3546a8d51aa3545c8e11723cc5c84d17201c5c9ad114b30e7,0x11aa3516c8d51aa3545c8e11723cc5c84d17201c5c8f1120b38c6,0x23546a8d45b23546a8d51aa3545c8e11723cc5c2db17201c5c9ad120b40e7,0x46a8d51aa3546a2dd1aa3546a8932f21946a8d51aa3546a8d5126274238d51aa3516b8d51165e42b8d51aa24c4e8931262498c,0x23546a8d51aa3645c8e11723cc5c84d17201c5c8f1124b70bb] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_648 : SafeN bank4 648 12 := OneRow.joinRows (book := book) (width := 11) safe5 648 [0x8d51aa3546a8d45b23545c8f31721345c2df1727745c8f1114b48d1,0x45c8b91aa2e45c2df1722e45c8b91723545c8b85b62e45d8b91aa2e46a89117236908,0x46a8d51aa3546a8d51aa2445c80f1720345c80917201c5c803114b80dc,0x11aa3546a8d51aa3546a8d51aa3546a8d51723546a8d51a8b846a8d51163546a8d51aa354458471aa2294a,0x22e45c8d51722e4398b91722e45c8b91aa2e45c8631722ec5c8d51723545c89117236913,0x45c8b91722e45c8b917630c5c8b91722e45c8931862e45d8b91722e44988b13a2ec5c8931262ec5c8bb1264d960,0x2e31262413b8931263546a89317224c498d5124b74488d50ca3546a89317224c6189312624c498931722e155,0x2e24f23546a891126354488d5170b9079,0x8d51aa3544880d014b9cb18025a8b8879,0x5ce2e45c8b91222e4458b9120b906e,0x11722e4318b91722e45c2e647a2e45d8b91722e4398b90e62e4458b90e62ec398a91722e45d88b1762e42b88b1162ec5c8bb1166c1a2,0x8911263544888b3622445d8931162e1748d5116244488911aa2446d8b912224c488db1aa24129] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_660 : SafeN bank4 660 12 := OneRow.joinRows (book := book) (width := 11) safe5 660 [0x22e45c8b91722e46a8b91aa2e45c8b84822e45c8b91aa2e45c8d5170bac5c8d517224113,0x46a8931264444588b1aa3544589108e354458d50ae3544588b1162444588b1aa35108,0x23546a8d51aa354328d512224c6a8d51aa3546a29d1aa244888d51aa3546a8b912236c6a8d50ca2446a8b91221916b,0x46a8d50ca3546a8d51aa354328d512224c6a8d51aa3546a8931aa350dc,0x112224c488911aa244499111223546a8911223546a8d51221945c8911222446a8b91aa3511e,0x224c458931aa24c6a8931709146a893126354488d51aa24c5c89312624c4989312636c5c8b91aa3513f,0x44829f1aa22c4588b116354458d511622c6a88b1163546a88b17622c6a88b1722e108,0x11722e46a8b91726c45c8d51722e45c8b91723545c8b91722ec6a8b91aa2e46a8b91222e11e,0x2241508b853622c4588b1722e44588b1162ec4588b11622c5c88b17622c459b117622913,0x11aa3d46a8d51ea3546a8d51aa3d46a8bb1723546a8d51ea3545d8b93463546a8f51aa3d1512571aa2ec5c9a31aa3545d8d51726b9a2,0x11b23646c8d91b224c6c8d91b2364499571b2364888d91aa350c6,0x4498931aa364498931aa24c5c893122354328d51aa2e44989312624c6a8b91aa35108] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_672 : SafeN bank4 672 12 := OneRow.joinRows (book := book) (width := 11) safe5 672 [0x8b91722e45c8d51aa2e45c8b93462e45c8b91aa2e45c8d51723bc5c8d5172240fd,0x45c8b91722ec6a8b91722e45c8b85348f45d8d51722e45c8bb1aa2e0dc,0x45c8b91722e45c2ed1722e45c8b91722e45c8b917218c6a8b91b6248dc,0x22e45c8b90c62e45c8b912218c5c8bb0c615c5c8b91722e4452691722e9768b91722e45d8911762e4328911222ec5c8bb12211997,0x8b917218c5c9a31722e45c88b1722e9748b91722e45c8731722ec5c8731762e42b8b917222c5c8731762e45d88b1762e42b88a4d62e1ad,0x88b1722448888b1aa22c5c88b1721cc458b917222c4588a4d62e4458931aa22c6a8b912222c238931aa22c458930ce24181,0x11aa3546a8d51aa3546a8d51aa3546a8d511615c6a8d51aa3546a8d51aa11c6a8d51262411e,0x45c8b91722e45c8d51722e4318b91722ec238b91722e45d8731aa228dc,0x11762ec5d8bb1723545d8bb1522e45d8731722ec238bb1762445d8bb176118f2,0x46a8d51aa3546d8d51de3546a8d5120bac6a8d51aa2746a8d51aa3544526d1aa3546a8d508e354488d51aa354488911222418c,0x45c8b91722e45c8d51aa2e45c8b90e62e45c8d51722745c8d5172240dc,0x45c8b91723545c8d51722e45c2411aa2e4338b91722e0b0] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4_684 : SafeN bank4 684 8 := OneRow.joinRows (book := book) (width := 11) safe5 684 [0x11722e45c8b91aa2e45c8d51722e45c8b91722ec6a8b91aa2e46a8b91222e0f2,0x45c8b91722e46a8b91aa2e45c8b91722e45d8d51723545c8d5172240dc,0x23546a8651aa3546a8911263546a8d51aa354498d51aa350bb,0x46a8d50ca3546a8d51aa354328d512224c6a8d51aa3546a8931aa350dc,0x46a8d51aa3546a8d51aa3546a8d51aa3546a2ef1aa354458571aa3545c8d51162e108,0x23546a8d51aa3546a8d5172354458d51aa3546a88b1aa2e0bb,0x8d51aa3546a8d51aa2445c80f1720345c80917201c5c803114bb8d1,0x45c8b91722e46a8b91722e9208b91722e45d88b1723545c8d5172228dc] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
theorem safe4 : ∀ i t, bank4 i = some t → ¬Possible full target t := pageAfter (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe c4_0 c4_12) (appendSafe c4_24 c4_36)) (appendSafe (appendSafe c4_48 c4_60) (appendSafe c4_72 c4_84))) (appendSafe (appendSafe (appendSafe c4_96 c4_108) (appendSafe c4_120 c4_132)) (appendSafe (appendSafe c4_144 c4_156) (appendSafe c4_168 c4_180)))) (appendSafe (appendSafe (appendSafe (appendSafe c4_192 c4_204) (appendSafe c4_216 c4_228)) (appendSafe (appendSafe c4_240 c4_252) (appendSafe c4_264 c4_276))) (appendSafe (appendSafe (appendSafe c4_288 c4_300) (appendSafe c4_312 c4_324)) (appendSafe (appendSafe c4_336 c4_348) (appendSafe c4_360 c4_372))))) (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe c4_384 c4_396) (appendSafe c4_408 c4_420)) (appendSafe (appendSafe c4_432 c4_444) (appendSafe c4_456 c4_468))) (appendSafe (appendSafe (appendSafe c4_480 c4_492) (appendSafe c4_504 c4_516)) (appendSafe (appendSafe c4_528 c4_540) (appendSafe c4_552 c4_564)))) (appendSafe (appendSafe (appendSafe (appendSafe c4_576 c4_588) (appendSafe c4_600 c4_612)) (appendSafe (appendSafe c4_624 c4_636) (appendSafe c4_648 c4_660))) (appendSafe c4_672 c4_684))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_0 : SafeN bank3 0 12 := OneRow.joinRows (book := book) (width := 11) safe4 0 [0x4438911160d44888a00e2444583512222c480051160d44888b06a244438911160d44388b10c00c4300112222c458351160d4458531160d44583511622c4588b11622c1a88b06a0d44583511611a68,0x224c498871162400689312002c4986712224c4e89107624c4388712224c4883b0a40244986712224c5589110e21c2988f24a24c2988600224c4884710e0ec4886512214c488911222442383b0962442383b12619c488471220eacb,0x8d91b236c6c8d910e22c490111b2248078d91262ac6c8871560d4258d9126364498ab08e12c6c8931563646d88710e24c6c89315623c6c8931563644988710e1546c89315621c4989312624c558931562aa89,0x224c4988b122240098931220ec4986712224c4e89107624c4589112224c488931561544883b0a40244989111622c2b88b0a622c1a8931220ec458910ca244298911222444883b1221944883b08e12c4883b08e24c33891076242cb,0x224c4988b1222442389312224c6d86312211c2992512622c488911262441d8930ce2444900f12002c4989111622c2b88b0a622c1a89312211c458910ca24423891122244488471221944884708e12c4884708e24c3389108e242cb,0x4498931162444884712619c488931b6244238931162444889312004c498671222480889001a24c4888b08e22c2b8a90de24c4e88a00e24c488471162443289108e244488471222442389108e11c4884712211a94,0x445891126244238931262441a8d512619c488d912636c4989108e24c4989312624c6a8d912624c6a8d91263545d8d31aa244498d51aa24c49893126249e4,0x89312622c4889002e24c3389117a24c488931220ec4988b1222441d8aa02a24c338911262ac488931220ec4585312222c4589311622c4883b12214c488db0c624c338911222446d8910762444884707612a89,0x11b006c6c8d91b224449892032364498d91262ac6c8911b224c55847096364498d91262ac6c8db12224c498db11e364498d91262ac6c893156244488d9122364498931264dc618931262aa52,0x44989310e22c4883b12619c4801d1262444989107624c4388712224c6d8c112224c4883b0740544989108e21c2983b0962444388712621c498910ca2441d847096244238910a62446d86312619c4889112236c488911220eac0,0x112624c4589112211c4986712224c4884712622c4889003a24c3389112407c488931222f44989108e22c5e89111611c4589311624c4884712211c488db0c6244488911b62442389112211a52,0x112624c458ab1222442389313a2444989108e11c248931162444883b12619c488920322444989002e24c4884711614c2384b12222c4589311624c488470ca1244884712211c4884712236c318930ce244488911b62442389112211ad6] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_12 : SafeN bank3 12 12 := OneRow.joinRows (book := book) (width := 11) safe4 12 [0x222c4889312211c6a8930ce24c488471262444989312211c4989312624c6a89312624c6a8d912624c6a8931aa3645c8d912624997,0x44389111409c4888b06a2444589004a22c1a8911160d44888712222c1a887116218118860422444583510e22c4588b11622c4588b1160d4458351160d44588b0ae0d4458571160d44588b0ae0d43788b0a614a94,0x110e2444888b1ce21c438d511621c4883b10e2444588710e2181489111621c4388712221c4586310e21c6a8b910e21c498d51aa351a2,0x88712222c488471162b44888b122228168911160d4488671162441d88712222c438860562444588b1160d44588b11614c4588b11622c458631160d44588b06a22c2388b0ae0d41b88b0a614a5d,0x22181d8871164ec7303911621c4588606c0d44303311619c4388727221c4388710e218158870ce21c4388604221c438870a40c42588710e21c4302f10e18c4380510e21c0088707621c298870a614a73,0x11164f44388b10e2444389310e21c5c88712621c438d50a621c4588b10e0d44388710e22c4383512221c4388711621c4889110e21c2988710e149ce,0x24fc4888a07a21c438871aa21c4583512221c4888710e2b4488871160d46a8870ce21c488d910e21c6a8870ce21c6a8d517221c43887126354438531aa351ef,0x224c4984710e24c489411262444989107624c4883b126244498910760d01f8931220ec2b83712621c4989110e21c9c8931220ec43891122244488911220ec48891076244488910a614a47,0x221c4888b12211c458ad12222c4888a0822444589107621c4888b10e218198911160d44386706a1244588b1160d44588b1160d44588b11622c458631160d44588b06a22c2388b0ae0d41b88b06a0d273,0x4438911162442388a08624445891114104488671162441d88712222c4388606e2444502d10e19c4588b1160d44588b11614c1a84b11622c4588b11618c4583511622c1a88b08e22c2b88b06a0d268,0x22891116244a188b122228218911162b448867116244a09111ce2281e93c072244458ad1ce19c4588b15a2281388b11615c458bd11622c4588b11618c458bd11622c5e88b08e22c2b88b17a2f268,0x111624c2389108e24c4884706811c4989108e15c1b89311624c489431262444989108e24c4884712622c4989111622c9d89312211c458911222444889112211c4889108e244488910ae15a52] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_24 : SafeN bank3 24 12 := OneRow.joinRows (book := book) (width := 11) safe4 24 [0x88b126244238911162b44888b12224445835122244458351aa2443389110e24c488911223544903b122354488671223546a8b9122244498d51aa351d9,0x89110e2282288710e3544388710e354458871220ec4389111621c4388606e2444388b06a3544386710e3546a8b910e21c498d51aa351ad,0x221c4888b1ce21c438d51163544886510e2444588710e2181488710e244438d510e3546a8b910e21c498d51aa3516b,0x222c9e88712221c4588712621c438d911e21c4389310e22c4588706a21c6a88711621c1a88710e2444388b10e21c4389112221c4388710e149c3,0x110e2444589108e22c568911162444583512222c1a8910ce22c4883b10e2444588710c0a44888b06a21c3388b11622c1a88b11615c4585311622c4588b11618c4583511622c1a88b08e22c2b88b0a614a7e,0x1244988b1ce21c6a8871aa21c4988710e2ec2a8d512221c4389107624c4388605221c458d510e14c438d512214c4388b10e0d44388711621c438871aa351ef,0x88712622c738871aa21c6a88712221c6a8910ca21c458351aa22c4388b08e2444589112621c4883b1aa22c298871160d46a8930ce21c438d510e3544388710e21c4388710e21a31,0x11162444988b10e2b4458d51221944588b06a354438931201246a88b1aa22c4588b08e2444589112622c488471aa22c1a88b1160d46a8930ce22c458d51163544588b11622c4588b11622a52,0x44304f10e240268871aa21c6a88710e2444388609621c5d8551aa21c438bb1163544385310e218108d51222446a88b10e0d45c88711621c1a88710e21c430011162442388710e0044389107621c4883b1aa35294,0x1126244438860a221c438d510e3544388b08e2444889310e22c1a89310e2441d8d512619c438910763544986710e22c4888711621c4304b1aa21c6a8870a621c438d510e14c438860463546a88717221c4388702e21c4388710c00ad6,0x893122244458471222444884712624445835126244488471aa24c3389112211c6a8930ce24445891122244458911aa2446a8911201346a8911aa244488d512229c4889004a3546a8911722444889102e24448891120012b5,0x222c4589112222c6a88b1aa22c458900a013c6a88b1aa22c458bb11635445801116228138d512222c6a88b17222c4588b02e22c4588b11401c4589108e22c488471162442388b12211a47] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_36 : SafeN bank3 36 12 := OneRow.joinRows (book := book) (width := 11) safe4 36 [0x110e2444589108e22c568911162444583512222c1a8910ce22c4883b10e2444588710c14c4888b06a21c3388b11622c1a88b11622c2988b06a22c2b88b11622c4583511618c4583511622c1a88b08e22c2b88b0a614aaa,0xaa24c458e710e354438d510e24c438871761546a89112621c4883b1aa21c2988710c14c6a8930a624c498871163544385310e3546a88b10e0d45c88711621c438871aa35226,0x44389311639c438d510e354438911b221c6a8871aa22c4388b08e2444589112621c4883b1aa22c298871160d46a8930a621c438d510e3546a88717221c4388710e21a10,0x2244488911162444888b1160d46a88b1aa2442b8871262402a8d51163544588b11611c4589108e22c48893116244238d51160d44588b06a3544989d12622c458d51163546a88b17222c4588b11622a73,0x22e45c8b91722e4678b91722e4488b91762e45c8b91722e45c8b91221542a0571722e45c8b91762e45d8b91722e4488b91762e45d8911762e42a8930ce199ef,0x112624c4388b120164498911262441d8930ce2441d8930ce21c43891126244498910762382b8930ce24443887126244238870a60ec2588605224c298911222443289108e0ec258910c62441d89108e2441d8910762441d8930ce19ad6,0x449893126354498d511624c4889312224c498900b224c498d512619c4989119e24c498d51ce3546a89317224c498931262498c,0x22a83083508e1182f8db08e36c2305d1b60d41d83b1560ec5583a0b62ac2383506a0c44e8470960d42384708e11c2584709636997,0x89312622c4889115a24c488931220ec4989d1220ec498db1162444889312224c4883b0a818c498ab12222c4588f1262441d88b06a22c1a88b06a244488910762441d89108e2441d89107624c558931562aa89,0x8550e6338368730aa1cc1a06b11c1a42a8550aa154478540ce23c2a8550aa0d42a06511e1544783511e1503183b0be17981,0x8b91722e4a28b91722e45c8351721cc458b91762e45c8b91722e45d88f1721545d8b90aa2ec5c8b91722ec478b90aa22c5c8551762e45d88f1721545d88b1762e42a8b90a61544883b0761225d,0x893076248398871162403889312224c4883b12619c4883b12619c4385510e15448835126154488551260ec4888710e24c4883b10e14c1d94710c0ac43853122244488651220ec1d06f12218c4883b1220ec4883b1220ec4883b07416ae1] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_48 : SafeN bank3 48 12 := OneRow.joinRows (book := book) (width := 11) safe4 48 [0x89312622c488931222b44989112624c4883b1aa24c3389311624c498931aa24c338931220ec498b80d2354498d51223546a89317224c4989312624c498db1aa35205,0x112624c458911222b4498911262441d8930ce22c488911262444989107624c3389111622c4989107622c1a88b06a22c2989112224432891076244318910762441d8910762442389108e0ec258930ce19a7e,0x449893116244480751262444989107624c3388b122244498911262441d8930ce2444588b1262441d88b0a60eca488a05a22c1a89112224432891076244318910762441d8910762442389108e0e82e8930ce19a94,0x112624c4589112224c4807512619c488ad12619c4589112224c488931201c4a206d12619c4888b15a22c4989115a22c5e88b15a22c5e8911222443289117a2443189117a2440b89117a2442389108e2b02f8930ce19aaa,0x222c488931222b44989112624c4883b1aa24c3389312624c498d5126354498b80e6354498d51223546a89317224c4989312624c490611aa351c3,0x8bb1762eca58bb1762ec458bb1b223c5d8471b22ec5d8bb1762ec6c8bb11e364478bb0aa3645d8bb17622c5d88f1b223c5d8551b22ec6c88b1b223c5d8551b22ec478910aa1544883b0761225d,0x11722e45c8b917233c5c8b91722445c8bb1722e45c8b91722e45c8bb0aa2382b8b91722e45c8bb1721545d8b91722e4488b90aa2ec5c8bb1222ec5c8930ce199fa,0x449893116244488ad1262444989107624c3389107624c3388b122244498911262441d8540ae24c3389111622c4989107622c2988b06a22c2989112224432891076244318910762441d8910762442389108e0ec258930ce19ac0,0x8aa0f20d4238460ee36c238db08e12c6d8350760ec5583b1560e8378ab08e0d41a89d06a2742384708e5346d84708e12981,0x44989310e22c4807b1262444989107624c6d89107624c4e88710e244498911262441d88e0ca24c5589110e21c4989108e21c1a83b096218178931562444889107624c5589108e2441d8910762441d8931562aa94,0x224c490811162403f89312224c4883b12636c4883b1262744388712224c488931220ec4706712614c4888710c1f44988606224c298911222441d89108e0ec258910762441d89108e2441d8910762441d8930a614a9f,0x10a22c4388b1ce21c6a8871aa21c4388710e21c5d8551aa2444388710c20c4988710c0a46a8930ce2444388712621c4885310e218188d512214c4388b10e0d44388711621c438871aa35252] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_60 : SafeN bank3 60 12 := OneRow.joinRows (book := book) (width := 11) safe4 60 [0x224c458b910e39c438d510e3544889310e2184389310e2441d8d512619c4388710e21c5d8551aa21c438d510e14c438872723546a89110e0ec5c88712221c438871aa3521b,0x222c438931ce21c6a8871aa21c438871761546a8871163544385310e3544888712224c4589108e3544385310e218158d512614c6a88b10e0d45c88711621c438871aa3521b,0x112624c4388b12022c498911262441d8930ce21c438911262444989107624c3389110e21c4989108e21c1a83b096218198870a6244488910ca2442383b09624431891076244238910762441d8910760e8448930ce19aaa,0x44989310e22c4989011a24c488931262441d8d512619c4989312624c4883b126354498671262e8358d5126354498da06a3546a89312636c5c89312624c498931aa35210,0x44989212222c4808f1262444989107624c3388710e244498911262441d8930ce24443887126244238870a60ec2588606e24c558911222443289108e0ec258910c62441d89108e2441d8910762441d8930ce19a94,0x8911262ec488d5122354498911262445d8551aa21c488871223544884710e354488911aa244488471722444889112200448891122244238911222f4488910762444883b1aa35231,0x112624c4389312224c49891076354498671262441d8d512619c498d9126354498d51262ec398d5126354498db1163546a89312636c5c89312624c498931aa351fa,0x224c4909b2222444989011e24c3389011624c338e71ce2444909912224c480712941b4498671223984b04f126244238e71781fc4d93c07224c028911222443289108c250498910c62440289108e2448789100a240068930ce19acb,0x1126364488d51223544889312224c4809d1222ec678d512239c488871220ec488d512211c738d51222446a8910ca2444884717224431891122014488911aa2443289112211c5c8910c62444883b122244488911aa352aa,0x89311622c4883b12622c4309f12622c4883b1aa22c3288b1220ec6a8930ce22c49911116354458d511622c5d8731aa22c488d511615c4588b2763546a89111611c5c88b12222c4588b1aa3525d,0x88b124268488d510e354438871262e41d8871761546a8871163544383510e3544888712224c4589108e3544383510e218198d51262ac6a88b10e0d45c88711621c438871aa35231,0x221c458931202844989112624c4883b1aa24c3389312624c498d51263545c8931262e8398d51263544989a0763546a8931241e45c89312624c498931aa351ef] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_72 : SafeN bank3 72 12 := OneRow.joinRows (book := book) (width := 11) safe4 72 [0x44889312224c4889312224c5c8cf1222eca2893122244738911162442393d12624448891122244238911222444889112224448893126199b8,0x44989310e22c488ad1262444989107624c3389107624c3388710e244498911262441d8930ce2441d8930ce24443887126244238870a621c568930a6244488910ca244238910c62441d89108e2441d8910762441d8930ce19ac0,0x112624c498d51263544988b08e24c6a8931aa24c498d5126354498d510e3546a89317224c4989315624c498931262a976,0x8931262b449893126354498d512622c2389312224c4989115a35449867126244238d512619c498931b224c6a8931aa24c498d407a3546a89317224c4989302e24c4989312404231,0x224c4989115a2ec498d5126354498931162444889312224c4989107635449867126244238d512619c498d5126354498d527e3546a89317224c49893126249ef,0x89312622c4889312211c4989112624c488471aa24c3389312211c6a8930ce24c45893126244498d512619c49891076354498d5126354498d51223546a89317224c4989312624a31,0x4498911262446a8911aa24c6c8911aa2446a891116244458911aa22c6a8911222446a891172244488911222444889108e2444884712224423891122119e4,0x449893116244488ad1262444989107624c3389107624c3388b122244498911262441d8930ce2441d8930ce2444588b1262441d88b0a622c1a8930a6244488910ca2441d8910c62441d8910762441d89108e244238930ce19ac0,0x224c498931aa24c6a88b1262444989312211c6a8930ce24c488ad1aa24c33893126354498d512624c498d51223546a8931262ac5c89318624c49893126249ef,0x224c45893126244498d5126354498931162444989108e24c48893126244238d512619c498910763544986712624c6a8931aa24c498d51223546a89312406c5c89318624c4989312624a47,0x449893116244488ad1262444989107624c3389107624c3388b122244498911262441d8930ce2441d8930ce2444588b12622c1a88b0a622c1a88b0a6244488910ca2441d8910c62441d8910762441d89108e244238930ce19ac0,0x4438911160d44888b15a244458911160d4488651160d4488651160d44888712222c4388610e2442988b06a21c2988b1160d44588b1160d44585306a26c458350680fc4585311622c458571160d4458731160d4458351160d4458351160d2ec] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_84 : SafeN bank3 84 12 := OneRow.joinRows (book := book) (width := 11) safe4 84 [0x8911222446a8911aa24445835122354488d512221c6a8911aa244488d51220ec488910763546a8911722444889112224181,0x224c498931222b4498d5126354498931162444889312224c4989108e354498671262441d8d512619c498d5126354498d51223546a89317224c49893126249ef,0x89111624c4588b1aa1546a89112621c6a88b1aa22c458d511614c458d512222c48893116244238d511614c4588a05a3544989d1aa22c5c88b11622c4588b1aa35205,0x89111624c458d5116354488931ce354458d511622c458d51163544888b12224c4589108e354458bd11622c568d51262746a88b17222c4588b116229d9,0x22a85383508e118528db08e36c230a31b60d41d83b1560ec5583a1122ac2383506a0c44e8470960d42384708e11c2584709636997,0x21542b8570ca15c328570ca1cc318570a614c328570a60dc478530ae15c2b8571521cc2b8570aa15c188470921216b,0x1126194490ab1161544885712211c1a0a91261cc488531261944589112224c488931220ec498671220ec4986712222c4589312211c4583508e524450411160d4488911221944884712218c4884712211c4884712211c4884708c28ad6,0x112624c4589112224c488470682a4498671162444889312224c4808b12619c488ad12619c4888b08e22c4989108e22c5e88b15a22c5e8911222443289108e2443189108e2442389108e2442389108e118528930ce19aaa,0x11162444989108e24c48893126244238d512619c4989312624c49890156354498d5126354498d51223546a89317224c4989312624c490a71aa351ce,0x8931262285689112224c488470682a4498671162444889312224c4808f12619c4807512619c4888b08e22c4989108e22c5e84714e2282189313a244488910ca244238910c62442389108e2442389108e244238930ce19ab5,0x11162444988b10c2b4458bb0aa3544888b1242446a88b1aa22c458d51160d4458d512222c48893116244238d51160044588a0823544989d1aa22c5c88b11622c4588b1aa35226,0x88b12224c488471262444989312211c6a8930ce24c4988b12624c49890156354498d5126354498d512629c488d51aa24c5c89312624c498931aa351d9] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_96 : SafeN bank3 96 12 := OneRow.joinRows (book := book) (width := 11) safe4 96 [0x44989312624c498d51263544589112224c488931262441d8d512619c4989108e35449867126364498d5126354498d510e3546a89317224c49893126249e4,0x112624c4589112211c4986712224c4884712622c4889016224c338911242bc488931222f44989108e22c5e89111611c4589311624c4884712211c488db0c6244488911b62442389112211a52,0x4498931162444889312211c4986712211c498671ce2444889312224c4809712619c488ad12619c4589312211c458bd1162b44989d1222444886512211c4886312211c4884712211c4884712211a68,0x44989312624c6a8931aa22c4889112624c488471aa24c338931222b46a8930ce24c488931262404c8d51263544986712624c498d51ce3546a8931242bc5c89318624c4989312624a3c,0x2cc4888b11622c430ad1aa22c6a88b0ae24445892136354458d511622c458d51163544888b12224c4589108e354458bd11622c568d51262746a88b17222c4588b11622a1b,0x88b1222444989312211c6a8930ce24c488471aa24c3389312624c6a8931aa24c6a8931aa24c498d51223546a89317224c49893126249ad,0x449892166244498d5126354498931aa24c6a88b1222444989112624c4808f1aa24c338931222b46a8930ce24c498d408a3546a89317224c49893126249e4,0x44989312624c498d5126354458911262442389312224c4989108e354498671262441d8d512619c4989112624c4809d1aa24c6a8930ce24c498d51ce3546a89312407c5c89318624c4989312624a68,0x4438911160d44888b15a244458911160d4488651160d4488651160d44888712222c4388613e2442988b06a21c2988b1160d44588b1160d44585306a29c4583506811c4585311622c458571160d4458731160d4458351160d4458351160d2ec,0x2cc49891116248488d5116354498d510e3508f,0x222c4889312211c4989112624c480b71aa24c3389312624c498d5126354498d5126354498d51223546a89317224c4989312624c490b51aa351c3,0x222c4889312211c4989112624c480b71aa24c3389312624c498d5126354498d5126354498d512629c488d51aa24c5c89312624c498931aa351c3] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_108 : SafeN bank3 108 12 := OneRow.joinRows (book := book) (width := 11) safe4 108 [0x112624c4589112211c49891126244238930ce244238930ce22c488911262444989014224c3389115a24c3389111611c4589312211c458771162b44989d1222444886512211c4886312211c4884712211c4884712211aaa,0x44589112224c4989108e35449867126244238d512619c4989312624c6a8931aa24c6a8931aa24c498d51223546a89317224c49893126249b8,0x8b91722e05d8621722e4618b91721cc5c8b91160d45c8bb06a2e45c85517230c5c8b90aa2e45c8870aa2e45d8b9172154398311721545d85511e2e42a8b91162e45d8b911622c5d8b911622a5d,0x89312621c4589017e24c618911262441d8931202f44988710e2441d893186244498911262ac4883b10e1544389312221c1d8871262441d8910aa2441d83b1222441d8911222444883b1b653a5d,0x224c4988b122244238aa18224c61891126244238931162444880712630c488931202f4498911262ac488471160d44589312222c4588b12211c4884712211c23893186244488471222444884712236a73,0x112624c458ab1222444989108e24c6189108e0e8608931162444883b12630c488931202fc498911262c4488471161542384b11624c4888b11624c4884712211c4884708e2cc4884712211c23893186244488471222444884712236ad6,0x222c4889312211c5c8931862444989312211c4989312211c4989312624c5c89312624c5c8931b224c5c89317224c4989312636197,0x4438911162442388b15a2444589111431c488671160d44888b1220ec4389107622c4388618a244338861862444588b1160d44588b0ae22c2988b08e22c4588b11618c4585311622c1a88b0e622c2388b06a22a94,0x22e45c8b91721cc5c8cf1722e45c88619e2e45d0cd17219c5c8b90aa2e45c8551722e45d85517219c5c8f51721545c85517221c5c8551722e45d8861962e42985510e21c5d85517214c4383b10c32273,0x222c9e88717221c5c88712621c438b917221c498d510e21c438b91162e44385517621c5d88b10e0d44388710e21c458871222444888707621c430c312222c2388710e2b21b,0x22e0698b91722e45c8b90e62e45c8901a22e45d83b1722e47a8b90aa2e45c8910aa2e45d8551721545c8b90aa2e45c8870aa2e45d8551721545c8551722445c8911222ec5c8911220ea47,0x22e45c8631722e45c8cf1722e45c8910762e45d83b1722e47a8b90aa2e42a8730622e4488551722e45c8551722e4438551722ec318b91722e45d89117214c2a8911222ec5c8911220ea47] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_120 : SafeN bank3 120 12 := OneRow.joinRows (book := book) (width := 11) safe4 120 [0x22e45c8b917218c5c8731722e45c88b0e62e45c8b90762e45c83b1722e4430cd1722ec398b90ce2e45c8731721cc5c88b1722e45c8bb1162e42b87311622c5d87317215c458471160d247,0x45c8b91722e4318b90e62e45c8b91761cc5c8671722e41d8b91703445c8b910c33c5c8bb0e62e4338b91ea2e4398b90e62e4458b906a2e45c8bb1162e42b87311622c5d87317215c458471160d268,0x22e45c8b91722e45c8d51722e45c8b91aa2e45c8b90aa2e45c8b90762e45c8b910c33c5c8b91761cc6a8b90ce3545c8b91aa2e45c8d5126219c3,0x11722e45c8b90e62e4568b91722e4458351722ec1a8b90ce2e45c8551722e42a8b917221c2a8b91761545c8671722e42a8b90aa2e4458b91761cc5c8531722e44588b06a2e42985511622c5d87317214c458471160d2aa,0x22e45c8b91722e4568b91722e45c8d51723bc5c8b91722e45c8b91723545c8b91721545c8b90c62e45c8351722e45c8910c62e45c8bb06a3545c8671722e45c8b91723545c8b911622c5c8d511622a73,0x45c8b91703645c8c31722e4398b91722186b8b91743545c8b90aa2e4618b91721545c8b91762e45c8551721544383b1721545d85511e2e42a8b910e2e42a8bb0aa2e43188710e2ec5c88717214a68,0x6d89311621c5c88717221c4389310e2e45c89112621c4883b17221c2a8871220ec5c8870aa21c4388710e2e4458b910e1544389110e21c4588710e2e44588717214a10,0x11722e4318b91722e06e8b91722e44883b1722ec1d8b9172154398b31722e42a8730622e4488551722ec618b91862e42a8551722e45c8870aa2e45d8b91722e4488b90aa2ec2a88f1222445d8b91222e27e,0x11722e45c8730a837c5c8c31722e4318b917222c398b917201c5c8c31722e41d8b91722186a8b91762e45c8731721cc458471720d45d8731522e4618b90e62e4458b91761cc5c87311622c5d8b91162e27e,0x22e45c8b90e6150708b91862e45c8631722e45d8731722e4038b91862e45c83b1722e4430d71722ec5c8b90e62e43988b08e2e41a8bb0e62a45c87317222c5c8351761cc5c86311622c5d8b91162e273,0x8b81c62e45c8b90c618c5c8b90e622c398341c22e45d87311c37c5c8b915a2e4618b91703745c8b81b43645c8bb1722e4398b90e61cc598b90e62e43988b08e2e41a8bb0e62a45c8c31721cc5c88b1722ec398b911622c5d8b91162e2e1,0x45c8b91722e0718b91722e45c8b91722e45c8b91722b45c8b91862e45c8b90aa2e45c8b910c35c5c8bb1722e45c8931722e45d8b91722e1b8] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_132 : SafeN bank3 132 12 := OneRow.joinRows (book := book) (width := 11) safe4 132 [0x22e45c8b91722e4318b91722e4488631722e45c8b917230c5c8b912218c5c8b91722e45c8911722ec398b90a62e45c8bb1222e4338c31222445d863172194488471721921b,0x45c8b91722e45c8631722e45c8bb0c62e4338b91722e4398b91862e45c8910c62e45c8b91722e4488b90762ec398b906a2e45c8bb1222e4338c31222445d863172194488471721923c,0x8b91722e45c8b9172244318b917618c5c8671722e45c8b91862e45c8910c62e45c8b90c62e45c8911722ec398b90ee2e45c8bb1222e4338c31222445d8631721944884717219231,0x112624c4388b12039c498c312224c4883b1262407289316221c4389107624c618911262441d8931562441d8870aa21c4989110e0ec430cb1262ac4883b1221544883b0762444883b1220ec4883b1220ec4883b1b653aaa,0x11722e45c8b91703ac5c8071722e44883b1722e8748b91be2e45c8b90aa2e42a8b91722ec2a8b90a62e42a8b90aa2e42a8b91761545c8531721545c8551220ec4883b1222445d85517214c4883b1220ea7e,0x22e45c8b91722e4318721da2e4618b9172244318b91722e45c86317230c5c8b917618c5c86717218c5c0d51722e4488b81d22e8668b90a62e4318b90c62ec608901ca2e4338c31222445d8631721944883b1721929f,0x22e45c8b91722e4318b91862e45c8bb0c62e4338b91722e4318b91862e45c8bb0c62e4338b90c62e06b8b91722445c83b17433c5c86717218c5c8631763044883b1222445d8631721944883b17219273,0x22e45c8b91722e45c8910c62e45d8631503b45c8671722e45c86317230c310f11722e45d86317219c5c863172154319511722e4488b81d62ec678b90ce2e4318b90c62ec608901de2e4338c31222445d86317219448805172192cb,0x11722e45c8b91722e46a8b91722e45c8631722e45c8d51722e45c8b91723545c8b90c62e45c0f31722e4488b91722e8668d517219c5c8b917621c5c8d510e351fa,0x11222487a8931222e4488b912224c5c8b912224c488871222e4488b912211c438871222445d891182244480bd1762446089112211c4989312224448891122244488910762445c865122244238911721927e,0x11222e4488b91222407a89312224c480f71722e44889312221c4883b1222e4488b912211c9e8931222445d8911822444883b1762446089112211c49893122244488911222444889100a2445c86512224423891172192aa,0x8b91863087c8b91862e45c8b91722e45c8931862e45c87317230c5c86317230c498c308e2cc5c8c317630c608b91862e45c8b917224c618b917630c5c8c31722e4498b91760ec5c8931262ec5c89317219a89] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_144 : SafeN bank3 144 12 := OneRow.joinRows (book := book) (width := 11) safe4 144 [0x45c8c317230c5c8b91722e45c8b917630c5c8b90e62e4618b90c62e46189318611c598b91862ec618c11722e45c8b912630c5c8bb1862e4618b917224c5c8ab1743445c8931262ec5c89317219a68,0x45c8b91862e41a8b917218c5c8931862e45d8c31803e45c8b91862e4618b90e62e42a8b90c62e46189318611c598b91862ec618c117230c5c8b91722e4498c31722ec618b91722e4498b917434c5c8931262ec5c89317219ac0,0x22e45c8b91722e46a8b91722e45c8731722e46a8b91722e45c8b91aa2e45c8b90762e45c8bb0763545c8b91762445c8d512235197,0x21544e8730c61cc310f41da18c548630e6154188550aa0ec5588f0aa1cc398a915618c248b30760ec548730761c96b,0x45c8c317230c5c8c31722e45c8b917224c618b917630c5c8b90e62e42a8b90c62e46189318611c598b91862ec618c117230c5c8b91722e4618931843d8788b917630c5c8c31722e4498b917633c5c8931262ec5c89317219ac0,0x45c8b91721cc5c8c31722e4318b917222c398b91761cc5c8b900e2e4618b91720ec5c8b910c3cc5c8bb1722e4398b90e62e4398b90e622c238b906a2ec398a91721cc5c88b1722ec398b911622c5d8b91162e294,0x22e4618b91862e45c8b91722e45c8931862e45d8c31722e4618b91862e4398b91862e4318b918624c618471662e4618bb1863045c8b91722e4498c31722ec618b91722e4498b91760ec5c8931262ec5c89317219a9f,0x112624c4388b1203ec498911262441d8931220ec4986710e21c4889312224c4883b12619c4888710e24c4884710e0ec4885510e14c488911222442383b096244318910a6244238911220ec1d8910760ea7e,0x224c4988b1222444989108e24c4884712619c4589112224c488931203ec4989108e24c3389111611c4589312211c458910e622c5e8911222444884712218c4884712211c2389112211c2389108e11a73,0x88b12224c488471262444989312211c4989312211c6a8930ce24c4989312624c6a893126354498b91aa24c5c8d512624c49893126249ad,0x4498b912624c498d51aa354498931aa354498931b63544989312619c4989312203c4880d10e024488071203f4488031223418c,0x8931aa24c6a8931aa24c6a8d512624c6a8d512624c6d89312203c4880d1ce024488071203ec4883312234155] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_156 : SafeN bank3 156 12 := OneRow.joinRows (book := book) (width := 11) safe4 156 [0x112624c4388b120404498911262441d8931203fc4986710e21c4889312224c6089107624c7a89108e1cc4888710e24c4883b10e21c398930a6244488911220ec4886312214c4883b122244318910762443189108e0eaaa,0x8931aa24c498b9126354498d51aa24c6a8d51263544989312619c4989312203c4880d1ce024488071204044880312200181,0x112624c4589112211c4989112619448847126194488470a622c48891126244498901fa24c4883b12619c4888b11624c4884711622c398930a62444889112211c4886312211c488471222443189108e2443189108e11aaa,0x22288210311622c4588b1721cc458d511622c6a88b11622c458d512615c4588b01e03c4380d10e0244380710e00c4381710e01197,0x112622c4510711622c458911b622c6c88b1b222c4889311622c3988b12222c4588b01e03c4386b10e3dc4395310e01c4381710e1a9a2,0x8931262446d893126364498d91262444989312624c4910312624c498931221fc4880f00a46c4895512201c488171221f981,0x4488931222444810620a244488911aa244488911263544986511603c0280d1160244580711600c4581711601160,0x11b224c498d5126364498d5172248828931263544989317224c4989312624c4986712203c4880d0160244880712200c48817122011a2,0x46c8d91b23646c8911b63646c8d91b23646c8d912603c4986b1261b4358d712601c498171261a934,0x4438911162442388b15a244458911160d44888b06a2443388b1220ec4389107622c438862122444583510e19c4588b1160d44588b11622c4588b11622c1a83511622c1a88b08e22c2b88b06a0d268,0x449893116244488ad1262444989107624c4883b12619c4589112224c558911262441d89312222c4589312222c4583511614c48891122194488910760ec48891076244238910a60ec258910ca19268,0x224c498871162408589312224c4883b1262441d8930ce21c438911262ac488931220ec4986712221c4389312221c1d88621224c29891122244328910762441d83b1222441d891076244298910ca19273] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_168 : SafeN bank3 168 12 := OneRow.joinRows (book := book) (width := 11) safe4 168 [0x2360868d91b236448893126364498ab1b224c558d9122364498d91262ac238d91262ac6c8db12224c498d91262ac6c893156364558911b224c488910763644989315624c498930ce19a47,0x224c4988b1222444989108e24c4884712619c4589112224887891126240858931222b44986712222c2388b1262444588b15a24c4e89112224432847122244238471222442389108e244238910ca19273,0x88b12224c488471262444989312211c4989312211c6a8930ce24c4989312624c6a8d912624c6a8911aa3544989312624c498d51aa351ad,0x46a8d51aa354338d51aa3546a8910ca3546a8d50ce354778d51aa354488471aa3546a8d50ca354488d51aa354488911222443980c2244443985d0e42e43980306a00210,0x46a8d51aa3546a8d51aa3bc6a8d51aa354488471aa3546a8d51aa3546a8d50ae3546a8671aa3546a8d512619c6a8d517203c5c80d1704545c85d1702ec5c80311600210,0x112624c4388b12046c49867120464498911262408b89310e21c4883b12619c48893156244498910761544883b10e14c4888710e24c438531262441d8910a62446d863122244488db07653c488911220ea7e,0x8931aa24c498d51b224cab8931aa24c498931aa3644989312203c4880d1ce0244810b1204744880312046155,0x2364498d9126354498d51aa364498d512615c498931aa19c498931aa24c498671263644989312203c4880d0160244811f1202fc48803120469c3,0x11b22ec6c8d51b224c6d8d91263646c8d91b23646c8d9126374498b11262c448809124484498031240614a,0x2364488d91263646c8d912636c6c8931b23646c8d9126374498dd12603448809124434498031240693f,0x224c498871162409289312224c4883b126240918930ce21c4389112636c298911262441d8930a62441d85512221c4389312221c438350a60dc49853122244488651222443183b12211c48891076244238910a6244318910ca192cb,0x1126354498d912624c6c8931aa24c6d8931aa24c498db126354498930ce24c6c89312203c4880d1ce0244812512201c48803120071a2] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_180 : SafeN bank3 180 12 := OneRow.joinRows (book := book) (width := 11) safe4 180 [0x224c4988b122244238931862444989108e24c488470aa22c4889100e24c618911262408e89312224c7589108e22c5688b1262444588b0ae24c4884712211c4884708e244488471222444884712236a73,0x8d91b23646c8d912636c6c8931b224c6c8d912655c6c8d9126374498b11262c47380912443c4980312407955,0x89312622c2989112211c4985712224c488471263d4488470e622c488911244844889312047c4989107624c3389111622c4989111622c1a85706e24c29891122244328471222443189108e11c4889108e2442389108e244318910ca192e1,0x23546a8d51b63546a8d50ae354498d51aa3546a8d51aa3546a8d51aa3546a8931723845c8e11723cc5c84d17201c5c95912229997,0x11aa350938d51aa3546a8d51aa3546a8d51aa354488b91723845c80d1721345c80717237c5c8df1160014a,0x46a8d51a849c6a8d51aa3546a8d51aa3546a8d51aa3546a8d51b63546a8911723845c80d1704a45c80717237c5c8df1160018c,0x23546a8d51aa354668d51aa3544989d1aa3546a8d51aa3546a8f51aa3546a8d51263542b8d51aa2e44989d12624c0780f0aa0342a8090aa01c2a803076059ef,0x11aa3546a8d51aa3bc6a8d51aa3546a8d51aa3546a8d50ae3546a8d51aa354498651aa3546a8b917203c5c80d1704ac5c84d17201c5c803116001ce,0x9b89311639c438d426a3544389310e21c4385512221c4389107624c4388626621c438d510e14c438862623544388710c4bc4388625a21c4388710e219e4,0x9d8d91204e44588b1b222c4988b11624c4e8d91162444588b1ba3744380d10e42c4395b10e4244380310c4b960,0x8d51aa3546a8d51aa3546a8d51aa3544e8d51aa3546a88b17203c5c80d1723b45c84d17201c5c80310c4f155,0x8d51a84fc6a8d51aa3546a8d51aa3546a8d51aa3346a8d51aa3546a95d17203c5c80d17202c5c84d17201c5c8031ce39181] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_192 : SafeN bank3 192 12 := OneRow.joinRows (book := book) (width := 11) safe4 192 [0x11aa3546a8d51a84fc6a8d51aa3546a8d51aa3546a8571aa3546a8d51aa24c338d51aa3546a13b17203c5c80d1705045c84d17201c5c80226e391ce,0xa389311639c438d428a3544389310e21c6a8d51162e44888710e2441d89310e218a188710e2444588706a3544388710e21c5688b10e21c458871722e1e4,0x127e3546a893126354498d51aa2440780c29213403802090518c6,0x8d51aa350a58d51aa3bc6a8d51aa244238d51aa15c6a8d51aa3546a88b0ae3546a8d50ae3542b8d51aa35448891122244708e10aa0342a84d0aa01c2a95f06a26a05,0x23546a8d51aa354b08d51aa3546a8d51a852c6a8d51aa3546a8d51723845c8df1721e45c14d17201c5c9211222696b,0x23546a8d51aa3546a8d51aa3546a8d51b63546a8d51aa354498671aa3546a8d517203c5c80d1723b45c84d17201c5c80310c53997,0x11aa3546a8d51aa3546a8d51aa3546a8d51b63546a8d51aa354498671aa3546a8d517203c5c80d17202c5c84d17201c5c8031ce001a2,0x11aa3546a8d51aa3546a8d51aa15c6a8d51aa3546a8930ce3546a8d517203c5c80d1705445c84d17201c5c80310e00176,0x46a8d51a85546a8671aa354238d42a63546a8d51160d4298d429e354338d51aa0ec6a8d51aa354458951aa354328d506a3541a8570963544e88b06a0d46a8d51aa0d46a88b06a0d41b8d51aa3544588b11622a94,0x11aa350ab8d51aa3546a8d51aa3546a8d51aa354328d51aa3546a8d517203c5c80d1723b45c84d17201c5c80311454976,0x8d51aa3546a8d42ae3546a8d51aa3546a8d51b63546a8d51aa3546a8d517203c5c80d1705645c84d17201c5c80311455181,0x11aa3546a8d52c23546a8d51aa4f89f8d51aa354b28d51aa3bc6a8d511455c6a8d51aa5946a1271aa22c4e8d51aa3544588b11622c0280c2b856c5684d15a58c0280315a00226] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_204 : SafeN bank3 204 12 := OneRow.joinRows (book := book) (width := 11) safe4 204 [0x46a8d51aa3546a8d51aa354451571aa3546a8d51aa3546a8d51b63546a8d51aa354498671aa3546a8d517203c5c80d17057c5c84d17201c5c803116001e4,0x8d51aa354238d51aa3bc6a8d51aa244238d51aa15c6a8d51aa3546a88b0ae3546a8d50ae3542b8d51aa35448891122244708e10aa3cc2a84d0aa01c2a95f06a29a05,0x8b917059c5c8b908e3d45c15f20c56c5c8b9172228ac8b91ea2ec2a9671722e0a68b91722e45c1482822e45d16517219c5c8b91704a45c88b08e2e45d8722c62e4298b917222c458bb0c62e41a88b1162ec398b908e2ec3188b068582e1,0x8b91722e45c8b82ba2e45c8b91761cc5c8b91722e45c8d51722e45c16b1722e45c8b9172228ac8b91722e45c8bb1be3545c8d51723545c88b1705a1d9,0x11aa3546a8d51aa5946a8d51aa3546a8d51aa350b68d51aa3546a8d51aa24c6d8d51723845c8f31721345c16b17201c5c8f1116299a2,0x46a8d51aa354b58d51aa3546a8d51aa3546a8d51720145c88117059c5c84d1725a45c80311600134,0x22e45c8b91aa3d45c8d51ea2e45c9071723545c8b91722e45c8b91723545c8b91722e0958b91722ec318b91722ec5c8bb06a3545c8d51723545c88b1720d1ef,0x89312622c4889115a24c488931220ec4989107624c338870a62444889312224c4883b0a85bc4989111622c4989111614c4583512214c48891122244488631220ec488910762441d8910ca2442a85512619a89,0x44989310e22c481731262444989107624c4817112619c4388712224c488931220ec4716f12619c4888710e24c488870a6154430290a6244488911220ec488631220ec488910762441d8910ca2442a85512619a94,0x89312622c2989112211c498911262442385706e24c4589112224c488931205c44989107624c3389111622c4989111627445835122194488911222444886312211c4889108e244238910ca2442a84712619a89,0x4498931162444889312211c4989108e24c3388b12224449891126240b98931222b44986712222c2388b1262444589d0e622c568571222444889112218c488471222442389108e2443289108e11a68,0x11162444989108e24c48893126244238931262441d8d512619c4989312624c498d512624c6a8d51722446a8b912624c498d51722e1a2] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_216 : SafeN bank3 216 12 := OneRow.joinRows (book := book) (width := 11) safe4 216 [0x112624c6a8931263545c8931aa2e4498b912624c498d512624c4986712203c4880d27a0244880712200c488171205c976,0x46a8d51aa3546a8d51aa3546a8d51aa354498d51aa3546a8d917203c5c80d1705d45c80b17201c5c80312605960,0x45c8b91722e47a8b90e62e45c8b90ca244398b91761cc298b91722e45c8b9172240ba8b91760ec5c8671722e45c8730e62e4488b91761cc5c8571722e45d89117618c5c8571222445d86317215c5d84712211a94,0x88630621c4818110e350bf8d510e21c4888710c5f4438870aa21c438bb10e3544385310e218bd8d51222446a88710c5e45c8870aa21c4388702e21c4388710c5dc4389107621c438e510e21c028871220ea89,0x2228c48931aa22c4588b1263544585711622c6a8d511615c5d88b1163546a88b11461c458d50ae24c4588b01e03c4380d10e0244380710c6144386b10e391ef,0x88a31c6344588b11622c4588a31622c458d511622c4588b1163544585701e03c4380d10e0244380710e00c4381710e01181,0x88a32a22c4919311622c45893116228c888b1162e44588b12624c4588b12622c451871ba3744380d10e0244390910e2c4438b110c5e1ad,0x11aa3546a19d1aa350cd8d51a86646a88a32e3546a8571aa3546a8d50ae3546a8d50ae3546a88b1aa15c6a8d5172228c888a31622c0780f0aa0142a8090aa5bc2a86a2fa5b226,0x8d51aa3546a8d51aa3546a8d51a865c6a8d51aa3546a8d511622c4988b17203c5c80d1720245c8071720145c80510c67981,0x11aa3546a8d50ce3546a8d50ce3546a8d50ae3546a8930ce3546a8d51aa3546a8d51aa3546a8d51aa350c918d17203c5c80f1720345c80917201c5c87e302059fa,0x11aa3546a8d51aa3546a8d51a86646a8d51aa354458d51aa15c4588b17203c5c80d1720245c8071720145c80310e05976,0x46a8d51aa3546a8d51aa3546a8d51a866c6a8d51aa3546a8d434063c4918917203c5c80d1720245c8071720145c8043060598c] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_228 : SafeN bank3 228 12 := OneRow.joinRows (book := book) (width := 11) safe4 228 [0x8d51aa3546a8d51aa3546a8d51a86746a8d51aa3546a8671aa22c4588b17203c5c80d17068c5c8071720145c80510e05981,0x2218d58871206a4438d434e3544388712221c4397110e3546a88b17221c438bb10e3544385311621c1a8d51222446a88717221c2a88b10e21c0b88711621c431a510e2441d8871220ec4588706a21c4883b1722e29f,0x11165cc498d511622c458931aa2444588b1aa3544585717622c458d51aa22c458d50ca24c458930ce24c4588b01e03c4380d10e0244380710c6b44386b10e001fa,0x88a35e22c458d511622c4588b1aa354458b91aa22c2b8911162e46a89111611c5c88b0e622c4888b01e03c4380510e0244396f10e1ac4304b10e5c1d9,0x224c4988b126354498d51aa3546a89220624c0780f01a0240387e0986a0e7,0x35e3546a89020a244498931265cc0780d01201c0280409c6a8c6,0x23546a8d51aa3546a8d51aa19c6a8d51aa3546a8651aa354498671aa3546a8d51aa3546a88a32e3546a88b17203c5c8051723dc5c80917201c5c86b10c6c1ef,0x46a8d51aa3546a8d51aa19c6a8d51aa3546a8d51aa3546a88a3323546a88b17203c5c9151723dc5c97517201c5c91510e0018c,0x8d51aa19c6a8d51aa3546a8d51aa19c6a8d51aa3546a8651aa354498671aa3546a8d51aa3546a1ae3363546a10717203c5c8051723dc5c80917201c5c86a0a200205,0x46a8d51aa3546a8d51aa3546a8651aa3546a8d51aa3546a88a33a3546a88b17203c5c8051723dc5c1b317201c5c86b10e0018c,0x23546a8d51aa3546a8d51aa3546a8d51aa3546a88a32e3546a88b17203c5c8051725dc5c80917201c5c86b10e0016b,0x23546a8d50ae3546a8571aa3542b8d51aa15c6a86511615c298d50ae3546a8d51aa15c6a8d50ae350d888b12a3546a8d50ae3542b8571160d46a8d51aa354328d50ae2e44588b1160d44583511611a73] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_240 : SafeN bank3 240 12 := OneRow.joinRows (book := book) (width := 11) safe4 240 [0x22e45c8b90e62e45c8731722e45c8630e622c398b91761cc298b91722e4398b91722e0d98863462e45d1b51722e45c8b91722ec458bb17215c458351162ec548b90ae22c458bb1522e42b8bb1160d273,0x11aa3546a8d51aa3546a8d51aa354338d51aa3546a8d50ca3546a8930ce3546a8d51aa3546a88b17203c5c80f1720345c80917201c5c86b10e001ce,0x1bf12622c738871a86f46a88712621c438870aa244498871220ec6a8870a621c431bb1aa24c2989312621c438d510e14c438863723546a88710c6dc5c8870aa21c4388710e21a31,0xe28d912070c4588b1b222c4589313a22c498d917624c458d91b222c4588b1ba3744380d10e42c4385d10c7044380310c6d98c,0x46a8d43923546a8d51aa3546a8d51aa24c6a8d51aa3546a88b17203c5c80d17202c5c85d17035c5c80310c71960,0x46a8d51aa3546a8d51aa240e48d51aa354338d51aa3546a8671aa354338d51aa354498d51aa3546a1c517203c5c80d17072c5c85d1703645c80237e059e4,0x1cf12622c738871a87346a88712621c438d51aa22c5c89112621c4883b1aa21c2988710e2b46a8930a624c4988710e3544588706a3546a88717221c2a88b10e21c458871722e231,0x89112235449893126354498d51aa2440780c3a21706d8020a8738d1,0x8d51aa3546a8d51aa354498671aa3546a8d51aa1946a8d51aa3546a8d51723f45c8fb1721e45c1d31703745c92112200181,0x11aa3546a8d51aa3546a8d51aa3546a8671aa3546a8d51263546a8d517203c5c80d17202c5c85d17201c5c80310c75176,0x46a8d51aa15c291d71aa19c6a8d50ca3542b8d51aa354458570a6350ea8d50ce3546a83b1aa3546a8d51162546a8d50ae3542b88b06a3544e8d50ce19c6a8571aa22c1a8d51aa3545c88b11622a68,0x11aa3546a8d50ce3546a8d51aa240e48d51aa3542b8d50ae3546a8d5122354238d50ce3546a8651aa2446a8651aa3545c8911222440280d0a87642a85d0a83842a80306875a26] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_252 : SafeN bank3 252 12 := OneRow.joinRows (book := book) (width := 11) safe4 252 [0x45c1dd1722e45c8631ea2e4398b90ae2e45c8571161cc291d91722ec399671722e0e98b91722e45c1d03962e45d1db17219c5c8631722e4398b91162e45d8731522e4338b91722ec458bb0c62e42b87311622c5d87317215c5d8471160d2ec,0x46a8d51aa3546a8d50ce3546a8d51aa354481c91aa3546a8d51720345c80f1707745c85d17038c5c80312200160,0x11aa19c6a8671aa3546a8d51aa19c6a8d51aa24c338651aa15c6a8671aa1946a8671aa1946a86712619c1d8951aa3546a8d51aa354498671aa3546a8d51aa244298d51aa3545c89312624a52,0x89312621c458903c624c481e112619c4889313a2441d89310e21c488931220ec1a00912224c5589110e21c2988f24a24c298862ee24c4883b10e0ec4886507617c48853122244488910760e8ef8910760ec4883b1220eab5,0x4618c23dc7b4318c30747ac618c03d230c2a8550c630c608c30aa1541d1e63ca3042a83b0763043183b16253960,0x224c498871162444989107624c618903f624c618903f224c4388712224c4883b0687dc4889310e24c4883b10e3941d8e510c7d42a1f31262ac488871220ec4883b1220ec4883b1222444883b0747c273,0x45521842c8510921041c8344e20a412271032050762ac1d8ab0741b90183a4005e4551fe3fa2ac1d83b07653ca883b0747798c,0x224c498871162411389312224c4883b124894482231262744388712224c488931220ec1a06512221c438931220ec4322107487c4321d0a486c498ab1222444883b0765444883b1220ec4883b1220ea73,0x224c49887116241178930ce241168924562444989045224c438871220ec498671220ec498ab12224c4883b0aa2441d8870a62441d88636e21c498870a624c4883b12214c488db0c62441d8910762446d83b29e2441d8911220eacb,0x21492524848c911218570a49011f23c47614c298530a48e11b8530a614c2921b0a88d4298532f48cc292311be5e16b,0x23546a8d44a23546a8d51aa14c6a8171a893c6a85710e22c6a8d51aa3546a8530a4934438871aa3546a8531aa14c291fd1721542a1f31aa14c5c8871aa14c6a8531721546a85310e3544383b1ca39273,0x8864c22192f88a4ba3992d88b10e22c432584ae2192a88b00a2192988646e21c4388710e218158870a621c29886372218bd8870a621c298870a48c4bc88710e21c4321d10e18c4380510e21cbd88700a21c298870a614ab5] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_264 : SafeN bank3 264 12 := OneRow.joinRows (book := book) (width := 11) safe4 264 [0x44388b27a21c0b26311621c4588710e21c4388f10e21c6a88710e354438d50a621c438e510e3542988710e218ff88710c7d44389110e21c4388710e21c4888710e14a10,0x11262493688b1209ac498911262441d8931ca2413489313a21c43891126244498910760d03389110e2193389310c8c4292651222444883b1220ec1d21f1220ec1d1e51220ec4883b1220ec4883b1220ea7e,0x4ea22c4388b1ce21c6a2731aa21c4388710e21c4385512221c438864e224c438864de2444388712621c4885310e219188d512214c4388710c884438863ce21c4388710e21a26,0x110e22c4527912222c4888b06a244bf88a4ee2442388b12222c4388712222c2a8870aa0d4be88711e149268910aa21c4388b11622c1a88b0aa0d10188b06a0d0fb88b0aa22c4588b0aa22c1a88b11e22c1a88b1160d44883b07617ad6,0x224c4528110e39c438d44fe3544889310e2193e89310e2193d88710e21c438870aa21c438d510e14c4388646e3546a88710c8145c8870aa21c4388710e219ef,0x111621c498e710e351418d510e21c438870aa21c438d510e14c438864a63544888712224c438910763544385310e218158d512614c6a88710c81c5c8870aa21c4388710e21a26,0x449865124a594a89052624c488930ca2414885651e24c332824fe244498911262441d8930ce240de17f126244522732f09a4bc28c4a8a2c2989112224432890450889048910c4a20f489100a244528912f624402891074a19428930ce19aec,0x46a8911aa2446a85712624c6a8651222293b891126244728911c898c6a24f12621c43891122241058911207ec488911207e448891122244488911222441d89312619a10,0x112624c4388b1262414d89312224c4989053224c498931262441d8931aa24c338931201ac498d51263912b8d447e3546a8931248945c89318624c49893126249fa,0x224c492a11162414f89312224c482910aca3c4986710e21c4889312224c4883b06a244438871262441d8870a60ec728864b214920893156244488910ca2441d83a53a2443183a3d62441d8910762441d8910762441d8930ce19acb,0x112224c5d8911aa2446a89312224c4888b0aa21c48887122354488e510e351218d51222446a8911208345c8910c6244488911223444889100a24448891076244488d1122244028911220ea52,0x89312621c4989112624c4883b1aa24c33893120a8c6a8930ce24c6c8931aa24c6a8931221cc498d5126394458d448a3546a8931248ac5c89318624c4989312624a05] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_276 : SafeN bank3 276 12 := OneRow.joinRows (book := book) (width := 11) safe4 276 [0x44989255e44448893120a7c49867120a4c498671ce39c4889255a244498900e09e0368911ccaa8c189312205c738e44d63949e25a4a091c4980512224448865120aa1532a5122188fc1e9122014488171223444880512078ac0,0x224c6c8911aa2446a89112624449890566244458cf12239c488871220ec488d5122394738d4492354488911aa244328911208b45c8910c6244488051222446a8910ca244482b1172244318911220ec488911222429f,0x112622c4589107624c4588656e24c45891076354458571162195a8d512619c4589322222c6a2951aa22c4588b0e622c458d511615c4588a4ba3546a88b1148545c88a3da22c4588b11622a52,0x44589255ca846a2971aa21c4389310e0ec438870aa21c438d510e394438864be3544888712224c43891076354438e510e2192a8d51262ac6a88710c85c5c8863de21c4388710e21a3c,0x88711624c482bb12624449893120ae44989312624c6a8931a8a04498931201cc498d5126391308d44963546a8931248645c89318624c49893126249d9,0x224c498871162415f89312200c4989107624c4883b12619c4388712224c4883b1262441d8930ce244438871262441d8870762442a8870a6244488911220ec1d2bd12218c488531220ec1d8911220ec1d8910760ea9f,0x8d91b222c48892586364492c11b224c398d911622c498d91262746c8930c63644988b116364458d9126274498932ce24c6e8dd076034858090763441d2bd07660205,0x8931aa24c6a8931aa2ec498b91261cc5d89312203c4880d10e60c4880712200c4880512234129,0x4498b912624c498d51aa354498931aa354498925823544989312619c4989312203c4880d10e02448807120b14488031223418c,0x11263544989312624c6a8931263546a8931263546a893124b1c4989312203c4880d01602448807120afc4886b12234176,0x23646c88b122249648d91263644989d1b222c458931b224c6c89311622c6c8931162744989312624c4e8931262740780f0760340580907601c1d803076059ef,0x2364498931aa24c338931b2248c78931263544986712624c5c893124b2c4989312203c4880d0160244880712200c4881712201197] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_288 : SafeN bank3 288 12 := OneRow.joinRows (book := book) (width := 11) safe4 288 [0x224c49887116241698932122444989107624c482d11262c4438871220ec498ab12224c4883b1262ac4883b10cb3c4389312221c1d88659a24c558910762441d8911220ec4883b1220ec4883b07653a73,0x46c8d85b2244492d71b224c6c89313a3644588b126364498d912622c452d51b224c49893126274c2985076034ad95b0764241d8e9074879b8,0xb7c4888b120b744588b11622c4589311622c452db1b224c4588b1b222c4988b1ba3744380d10e42c4395b10e4244380310c88197,0xb94492e31b22417088b1163644588b1262746c8d91b222c4588b1ba3744380d10e42c4398710cb3c4380310c8016b,0x46c8905d62297488b1263644588a5ce3644588b11622c4588b1ba374438b110e1e44380910e4244380310c81160,0x112222c6c2ed11622c4588b11624c458931b224c4588b1ba3744380d10e42c4390b10e4244380310c8194a,0x11b2364458911b2249778d91263646c8d912634c6c8d91262746c8d9126374498dd126034858091264244980312489176,0x8d91b0bd4488925e6364498d911622c498d91263644988b1163644988b13a24c498931262746e8dd076034858090764241d803074bc1ad,0x11263645c8931b224c6c88b12622c4989312624c4987312624c492f71223744880d10e0244890912200c488b112083176,0x23646c88b1b224c6c8d91763646c8d9126374498dd126034458091264244980312483913,0x8d91b0c1181301126364492f31b2349762e91263617f8931b22497e2fa32a364492dc5ae24c498925e624977893124b0c6e8dd162034858085f24245880244c84205,0x22ec6c8bb12624c498d912636449309124b844988b1262744989312624c49893126274498931223744880d216024482d3120c1c48803120849c3] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_300 : SafeN bank3 300 12 := OneRow.joinRows (book := book) (width := 11) safe4 300 [0x46c89112224c4e8d9122229858d912224c4e891122361808911222444889111642c6e8dd11603445809116424458031148518c,0x1122361828ba604bd44588b1b222c4e88b11624c458931b224c4588b1ba3744380d10e42c4330d10e4244380310c85976,0x11162446c89261e364498d91b23646c8d85d63646c8d91262c4498dd1262c485809126424498031248614a,0x44989310e22c48315126424488931220ec4989062624c3388710e2441d8931562444989107624c33891076218e08871262444383b10cc44498531220ec4883b1221941d8910762441d83b1222441d891076244298910ca192c0,0x23646c88b1b23644989d1b224c6c8d91262746c8d91763646c8d9126374498dd12603445809126424498031248a96b,0x1126354498931aa24c6c89261224c6a89311624c4e893126354498931b224c4989312203c4880d1ce02448315120c5c488031208b1a2,0x8d91263646c8931aa24c6a8930ce24c6c8931aa24c2b89238624c498d50ce24c4989d126354498930ce24c498931b224c4989312203c4880d0160244831912039c488031208ba31,0x8d51aa3518f8d51a8c746a8d51aa2298d8d51aa15c6a8d51aa3546a8571aa3542b8d51aa22c452d511622c708e10aa0342a84d0aa01c2a8e84ce391d9,0x46a8d51aa3546a8d519a3546a8d51aa3546a8d51aa24c6a8d91723845c8e11720345c84d17201c5c8e912639160,0x8d51aa3546a8d46463546a8d51aa3546a8d51aa3546a8d51a8c6c6a8d51aa24c4989d12624c708e1076034c498907601c1d8e9074c81ad,0x11aa3546a8d51aa3546a8d51aa3546a8d512624c498931723845c80d1721345c8071723a45c8df1223914a,0x23546a8d51aa3546a8d512615c6a8d51aa3546a8d91723845c8e11720345c84d17201c5c8e91263913f] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_312 : SafeN bank3 312 12 := OneRow.joinRows (book := book) (width := 11) safe4 312 [0x11aa3546a32d1aa3546a8926463546a8d51aa351958d51aa3546a3291a8c746a8d51aa24c4932712624c708e11be0342684c64a01c6f8e84d6391ce,0x8d51aa3546a8d51aa3546a8d519a3546a8d51aa3542b8d51aa354498931aa354498931723845c80d1721345c0eb170cbc5c8e9122391ad,0x8d51aa3546a8d465a3546a8d51aa3546a8571aa3518f8d51aa3546a8d51262746a2d91723845c80d1721345c33117201c5c8e84da391ad,0x8d51aa3546a8cd1aa3546a8d51aa3546a8d51aa3546a8d917237c5c8e117237c5c84d17201c5c8e912639155,0x23546a8d466a3546a8cd1aa3546a88a6663546a8571aa3546a8d51aa15c6a8d50ae3546a8571163542b8d51aa2e4452db11622c0780f0aa0342a8090aa01c2a8024e205a1b,0x23546a8d51aa3546a8d51aa3546a8d51aa351998d51aa3546a8d51aa2e46a88b17203c5c80d1723b45c84d17201c5c80310ccd997,0x8d51a8ce46a8d51aa3546a8d51aa3546a8d51aa3546a8cd1aa3546a8d51aa3545c95d17203c5c80d17202c5c84d17201c5c8031ce391ad,0x23546a8d51aa3546a8d50ae3546a3351aa3546a8d51aa2e46a88b17203c5c80d17202c5c33b17201c5c8e910e3916b,0x8d51aa3546a8d46723546a8d51aa354338d51aa3546a8571aa3546a8d51aa24c338d51aa3546a2df17203c5c80d170cf45c84d17201c5c8024ea391d9,0x89312621c4589068224c488931220ec4989067e24c3388710e244498911262441d8342de24443887126244438530aa219378524ca244488911220ec488630765444883b1222441d891076244328910aa15289,0x23646c88b122249a18d91263644989d1b222c458931b224c6c89311622c6c89311615c4989312624c4e8931262746e8dd0760348580907601c1d803076059ef,0x224c498d512624c6a8b91262e44989268a24c498d512203c4880d27a0244880712200c48817120d013f] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_324 : SafeN bank3 324 12 := OneRow.joinRows (book := book) (width := 11) safe4 324 [0x46a8d51a8d246a8d519a3546a8d5114d1c6a8d50ae3546a8d51aa3542b8d51aa15c6a8d51163542b8d51aa2e4452e711622c0780f0aa0342a8090aa01c2a8024fa05a10,0x8d51aa3546a8d51aa3546a8d468e3546a8d51aa3546a88b17203c5c8051721e45c80917201c5c80310cd2955,0x8d51aa3546a8d51a8d246a8d51aa3546a88b17203c5c8051721e45c34d17201c5c92110e05929,0x8d51aa19c6a8d51aa3546a8d51aa3546a8d51aa3546a2eb1726445c9931726445c98f1726345c92c50262955,0x23546a8d51aa3546a8d51aa3546a8d51aa24c6a88b17203c5c80d17202c5c80b17201c5c80310cd393f,0x8d51aa3546a8d51aa3546a8d51aa24c6a88b17203c5c80d17202c5c35117201c5c80310e05929,0x11aa3546a8d51aa19c6a8d51aa24c338d51aa3546a8d50ce3546a8d51aa19c6a8d5126354668d51aa2e4492ef12624c3180f0c6034678090c601c31802536059fa,0x23546a8d51aa3546a8d51aa354338d51aa3546a8d51aa24c6a88b17203c5c80d17202c5c35317201c5c80310e0596b,0x8670ccd89b08646be19c328666ba291ad34e696194338650ce0ec4a9950c8718cf8aa6b0d5c558650ca189aa83b0760e981,0x224c49375116241b989312224c482910aca3c4388712224c488931220ec1a37112221c438931220ec4336f074db44336b0a4da4498ab122244488651220ec1d36712218c1d3651220ec4883b1220ec4883b1220ea9f,0x8d91b0ddc488925e6364498d911622c498d91263644988b1163644988b13a24c498931262746e8dd076034858090764241d803074d99ad,0x8d51aa3546a8d46f63546a8d51aa3546a8d51aa3546a8d51a8de46a8d51aa24c4989d12624c708e10760342684d07601c1d8f1074db1ad] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_336 : SafeN bank3 336 12 := OneRow.joinRows (book := book) (width := 11) safe4 336 [0x46a8d51aa3546a8d51aa3546a8d51aa3546a37d1aa3546a8d51aa3545c88b17203c5c80d17202c5c84d17201c5c80310cdb98c,0x23546a8d46fe3546a8d51aa3546a8d50ce3546a8d51aa19c6a8d5126351bd8d51aa2e4492f312624c3180f0c6034058090c601c318026e4d79c3,0x8d51aa3546a8671aa3546a3811aa3546a8d51aa3546a89117202c5c80f1720345c80917201c5c803114d8155,0x11aa3546a8d51a8dfc6a8d51aa354338d51aa3546a8d51aa24c6a37717203c5c80d17202c5c38317201c5c8026e8d8976,0x44989271a22c4838b1262444989107624c3383b120a642b88710e244498911262441d834712244438871262441d88666e0e99088670e149c28930a6244488910ca2441d83a5e22443183b2a22441d8910762441d8910762441d8910c618aec,0x11b236445891124e3c6c8931b224c4e8d911622c498d91263644988b1163644988b13a24c4989313a24c4e8931262746e8dd076034858090764241d803074a71fa,0x11aa3546a8d51a8e446a8d51aa24c4e8d51aa3546a8d51aa3546a8d51aa15c6a8930ae3542b8d51aa24c4989d12624c708e10aa0342a84d0aa01c2a8f1076391fa,0x3951aa24c49893126354493231263544939117224c4939317224c4938f12624c4989312203c4880d0160244880712200c4829f120e29ad,0x3951aa24c6a8d5126354498d45ea22c0780d014e5c03802540e30d1,0x23546a8d51aa354338d51aa354498671aa19c6a8d51aa3546a8d51aa3546a8d51263544e8d51aa2e44989d12624c3180f0c6034058090c601c31803074e61ef,0x224c498d517224c498d51aa354498931aa354498925ee3544989312203c4880d10e02448807120e6c488031223416b,0x46a8d51aa3546a8d51aa3546a8d51aa3546a8d51aa24c6a88b17203c5c80d17202c5c39d17201c5c80310e05960] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_348 : SafeN bank3 348 12 := OneRow.joinRows (book := book) (width := 11) safe4 348 [0x45c8b91722e45c8b912218c5c8bb0c62a0768b91722e4318b9186189d38b91722ec318a874a2e4338b90c62e4678627462e45c891170c945d8cf1a4e845c86717218c5c8631763044839f1222445d86317219448805172192c0,0x46c8d875e65c4938f1b224c6c892726364ae95d126361d68931b224cae3aa3423644995c64e24c49893124b1c6e8dd162034858087524245880254ca91e4,0x224c6a89312635449867126364493ad12635449329126574493b312624c6a8931263644989312203c4880d1ce024483b1120e7c48803120aa1c3,0x46a8d51aa3546a8d512619c6a8d51aa3546a8671aa3546a8d5126351948d51aa2e4493b312624c318fd0c6034678090c4e8c31926556059b8,0x23546a8d51aa3546a8930ce3546a8d51aa3546a8671aa19c6a8d5126351958d51aa2e4493ad12624c3199b0c6034679990c4e9c3180255a059c3,0x46a8d51aa354668d51aa24c338d51aa3546a8d51aa3546a99717202c5c80f1720345c80917201c5c80322205960,0x23546a8d51aa351ca37f1aa3546a8d50ce3546a8d51aa3546a8d51aa24c6a3af17203c5c80d17202c5c3b517201c5c80255e05997,0x8b91722e45c8b90c62e4618631722e4488631722ec318a91722e45c86317230c5c8b917618c5483117219c5c86317233c5c8b91222e1978bb0aa34c5a8b90ce2e4318b90c62ec6089062e2ec318c11222445d8631721944883b172192e1,0x1126354498d912624c6a8930ce24c6c8931aa24c2b8932ba24c498d50ce24c4989d126354498931b224c4989312203c4880d1ce024483b71203bc48803120ac1fa,0x11aa3546a8d51aa19c6a8d51aa24c338d51aa3546a8671aa3546a8d50ce3546a8d5126354668d51aa2e44930912624c3199b0c6034679990c43c431802566059fa,0x46a8d51aa351dd8d51aa3546a8d51aa3546a8911722845c80f17248c5c3b91722845c8f111628134,0x8d51aa351dd8d51aa3346a8d51aa229c08d51aa15c6a8d51aa3546a8d51aa15c6a8d51163542b8d51aa2e44530b11622c0780f0aa0342a8090aa01c2a80256e05a05] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_360 : SafeN bank3 360 12 := OneRow.joinRows (book := book) (width := 11) safe4 360 [0x45c8b91722e1dc8f5170ed45c8b9170e59c18b9176154b38b9170d345c8b91722e45d3c6788f0c5c8671722e45c1a317221c5c33b176011e08b91722ec4330d17618c5c3bf10e21c5d83b17214c5d83b10cef294,0x11722e45c8b9172354318b91722e45c3cb1722e9e48d51722e45c8bb00a2e45c8b917221c5c8871723545c8d517221976,0x46a8d51aa3546a8d51aa354338d51aa3546a8571aa3546a8d51aa3546a88b17203c5c80d170f345c84d17201c5c80310e3918c,0x46a8d51aa3546a8d51aa3546a8d51aa354498d51aa3546a88b17203c5c80d170f3c5c85d1703cc5c80310e05960,0x46a8d51aa3546a8d51aa3546a8d51aa24c6a88b17264c5c9911726745c3cb1726345c92d10e62934,0x11aa3546a8d51aa19c6a8d51aa24c338d51aa3546a8d50ce3546a8d51aa19c6a8d5126354668d51aa2e44930f12624c3180f0c6034678090c601c31802576059fa,0x23546a8d51aa354338d51aa3546a8d51aa3546a8d51aa3546a8d51263544e8d51aa2e44989d12624c3180f0c6034058090c601c31803074f41c3,0x224c4988711624487893120f4c4986712224c4e89107624c4388712224c4883b156244498ab1220ec4989110e21c2b88f0de24c2988634a24c4883b10e2443283b0be244298911222444883b1220ec1d8910762429f,0x118630cd19a10c630c1d3d5186304cf8c30aa154318c3076544618c11861542a83b15a3042a83b076304318c107653976,0x112624c4388b12224c4883b12630c483db12630c483d912621c438911262441d8931860ec4883b06a244498871262441d8871ca21cd28547ae24c5589110e2441d8910762441d89107624448891182304488c11220eaaa,0x8527c2159ef8650ae1942b8370ca0d4238530a614c298524ca14c1a3dd0ae15c2b8570e60d42b85706e0d42b87306a0d981,0x11aa3546a3e51aa3546a8d50a63542b8d47c6354328871163546a8d51aa354298d50a614c6a8530a621c438d51aa354298d50a62e42a8547ae3542b8b910e354298d50a62e4398d50a621c6a8b90aa1545c85510e392aa] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_372 : SafeN bank3 372 12 := OneRow.joinRows (book := book) (width := 11) safe4 372 [0x88712222c1a89108e229f38911162444583512222c1a8910ca22c1a8867ba21c4888b10e219378911160d44385311615c458351160d44585711615c4585306a0dc4588b11622c458631160d44588b06a22c1a88b0ae22c3188b0a614ae1,0x221c4593d10e229f489110e22c4388710e21c5c88b17621c438d510e21c6a8871aa14c438871ca21c6a85710e21c4388734a22c4888710e21c4588710e2444388712221c3188710e14a47,0x224c49887116241f589312224c4883b12619c4829912619c4388712224c488931220ec1a05712221c438931220ec438530763944326f0a499449853122244488651220ec1d1f112218c1d9511220ec4883b1220ec4883b1220eacb,0x224c458d510e39c438d47de3544889310e219f689310e2441d8d512619c4388706a21c4388710e3546a89117221c438d510e14c438867ba3546a88717221c2a89110e21c488871722e247,0x111621c498e710e351f88d510e21c438d51aa22c5c88710e3544588706a3544888712224c438910763544385311621c1a8d512614c6a88717221c2a88b10e21c458871722e226,0x8930ca24a0240312100449891126194483ff0acff4498667e0fbc4889312224c4829912619c4883b12619c481cc34e24c488a428a5e1fd8347f214c4889112219448117122189fb99f12211c488a51225ec488471220e9fa3f312218c318930ce19b0d,0x46a8911aa2446a85712624c6a86512224c48891116244498911c8fa46a3e312621c43891122244483db122244483d91222444889112224448891076244488631222443189312619a3c,0x8931250244589080e24c48893120ffc2b3fd12619c4388712224c488931220ec498670762441d83512221c438931220ec43853076394438350a60dc4989d122244488651220ec48863074f54488471220ec4883b12211c4883b12218c318930ce19b0d,0x4488931762446a8911aa24c488931223546a89117221c48887122354458d50ae354488911aa2445c8910c624448891122244238911222441d8911220ec4889108e2444883b1722e23c,0x89312621c4989112624c4883b1aa24c3389312102c6a8930ce24c6c8931aa24c6a8931aa354498b9126354488d50ca3546a89317224c6189312624c498931722e205,0x89312504c88891126242038930ce242008930ce39c7389112504448893120fac4986720e2445694512239a071ab1262440b8e71ca4f1f33e47be24c4e8911222443289081a244313d933e2442389102e2446889108e244878910c618ae1,0x8931b22446a8911aa244498911262420a8911aa354488b912239c488871220ec488d51163542b8d51222446a8910ca244481191722443189112211c488911aa244328911220ec5c8910c624448847122244488911722e2b5] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_384 : SafeN bank3 384 12 := OneRow.joinRows (book := book) (width := 11) safe4 384 [0x44988b1162441d89311621a0c8931162441d8d512619c4588682e3544986711624c8888b1a900c6a88b1163546a89117222c458d511615c4888b08e3546a88b17222cd089111622c4888b1722e268,0x4458928250246a4051aa21c438931aa0ec438d51aa22c5c88710e3544588706a3544888712224c43891076354438e511621c1a8d51262746a88717221cd188b10e21c458871722e23c,0x221c458931210744989112624c4883b1aa24c3389312106c4989312624c6a8931aa354498931aa354498b9126354488d47c23546a89317224c6189312624c498931722e21b,0x112624c4388b12224c4883b12630c4883b12630c4842112621c4389112624c6183b12224c438931220ec4312d1220ec438ad07507c488871220ec4883b1220ec4883b122244488c11220ec4883b07612a7e,0x112624c4388b121094498911262441d89313a242118931b621c438911262444989107624c558531220ec2a89110e21c498910762189788706a14c1b89313a244488910762441d8910760eca88910762441d89108e2441d8910760ead6,0x11aa3546a4291aa3546a8d50a63542b8d50a6354328871163546a8d51aa3542985310e21c6a8d51aa14c6a8531aa14c6a8570a60dc5c8871aa14c6a8531aa15c6a85310e3545c85510c4c44383a84e12a7e,0x110e22c9e88711621c4888711621c4388717221c438d510e21c6a8871aa14c4388626222c6a85710e21a1388710e21c4588706a2444388710e22c438871222444386310e21c2988710e14a52,0x8931250c44589085e24c488931220ec4989d1210b4498db10e21c4889312224c4883b12614c298910761544888710d0ac4989107621c2988684e14c1b8911222441d8910762441d83a83e244238910762441d89108e2441d8910aa152e1,0x10dc4588711639c438d486a3544388710e21c438d51aa22c5c89110e21c4343312621c4883b1aa21c2988710e0d44888710e24c438910a63544385310e21a138d512214c4388710e21c5688b10e21c458871722e29f,0x11aa2446a8911aa15c498911aa15c498931222444989026a2421a89085a21c43891122244488908462444842112224448891122244488910762444886312624c3389312619a26,0x224c4988711624c4843b126244498931220ec6a8930ce24c4843912624c498931220ec6a8931aa24c338931aa354498b9126354488d50ca3546a89317224c6189312624c498931722e247,0x112224c4889312224c4889312224445945122244738911ce2421793d1a90a4498911222444889087a244484211222444889112224448891122189ce] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_396 : SafeN bank3 396 12 := OneRow.joinRows (book := book) (width := 11) safe4 396 [0x89312621c4589121e24c488031262441d8931220ec4986710e21c4889312211c4989107624c4884712619c4888710e24c4883b10e244398870a6244488911220ec4886312214c4883b0762444883b0762443189108e0eab5,0x1126354498d512624c6a8bb17224c5d89312203c4880d10e60c4880712200c488051220011e,0x224c5c893126354498d51aa24c6a8d51263544989312619c4989312203c4880d10e024488071210fc488031220016b,0x11b236445891124e3c6c8931b224c4e8d911622c498d91263644988b1163644988b13a24c498931262746e8dd076034858090764241d8030747c1ce,0x11b2364488a912624c6c8931b636448893126364498d9124e3c6c89312236c488d91262444989312636c4989312636c238dd1620348580908e4242380308c1d9fa,0x2244498d912636c6c8931b2364498db1b23646c8d91b23646c8d91262c4498dd1262c448809126424498031241e16b,0x2364498d91263646c8d31263646a8931244e44989112636c4989312624c498db12624c498931223744880d2160244890912200c4807b121091c3,0x46a8d51a91046a8d51de3546a8d512211c6a8d50ae3546a8d51aa354458571aa3546a85712215c6a8571aa35448891122244708e10aa0342a84d0aa01c2a8e906a26a10,0x11aa3546a8d51a910c6a8d51aa24c4e8d51aa3546a8d51aa3546a8d51aa15c6a8d51aa24c4989d12624c708e10aa0342a84d0aa01c2a8e9076391ce,0x11aa3546a9651aa3546a8931b63546a8d51aa3546a8d512510c6a8d51aa36c6a8ef1aa24c6d8d51aa3544989312624c238e11be0345684d08e01c238e908e269fa,0x23546a8d51aa354b28d51aa3546a8d51aa352208d51aa3546a8d51aa24c6d8d51723845c80d1721345c44517201c5c8e911626997,0x11aa3546a8d51b63546a8d51aa24c2b8d51aa3546a8d51aa3546a8d517237c5c8e11723dc5c84d17201c5c8e912626976] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_408 : SafeN bank3 408 12 := OneRow.joinRows (book := book) (width := 11) safe4 408 [0x44722222c6a88b1aa22c458d51aa22c458d511615c4588b1162444584711622c4888b1c23844380d10e1344380710e3a44307d10d0a9ad,0x4d38931aa24c6a8931aa354499111263544989312624c498db12624c498931223844880d27a134488071223a44807f1210b98c,0x269c6a8d488e24c6a8931aa2447080d099124038e81010c0bb,0x8d51aa3546a8d51de3546a8d51aa3546a8d51aa15c6a8d51aa3546a8930ce3546a8d517203c5c80d17112c5c84d17201c5c803116001ad,0x445911116354458d511622c6a8d511622c458d511615c488d511615c5c88b1722444584711622c4888b01e03c4380d10e0244380710e00c4308310d0c9e4,0x127e3546a893126354498d51aa2440780c89a134038021090d8c6,0x88b22222c6a88b1aa22c458d51aa22c458d511615c488d511615c5c88b1722444584711622c4888b01e03c4380d10e0244380710e00c4308710cfb1d9,0x893126354498d51263546a893126354498d512636c5c89317224c498db12624c4989312203c4880d27a0244880712200c4808d1210e9ad,0x112624a2888b12113c498911262441d8930ce2421c85710e21c4889312224c4883b12619c4883b06a244438871262441d88627a21c1a85306e24c29891122244328910762443183b2a2244238910762441d89108e2441d8910c618ad6,0x114c498d512624c6a893126354498d512636c5c89317224c498db12624c4989312203c4880d0160244880712200c4808f12113997,0x2298d51aa24c6a8931aa2440780d01515403802121140b0,0x46a8d51aa3546a8d51aa3546a8d51aa3546a8d51aa24c6a88b17203c5c80d17202c5c45717201c5c80310e05960] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_420 : SafeN bank3 420 12 := OneRow.joinRows (book := book) (width := 11) safe4 420 [0x89312517c458908ba24c488931220ec498670762441d85710e21c4889312224c4883b068e244986712221c4389312211c4383507612c4345b0a5164498531222444886512211c1d84b12218c4883b12211c4883b1220ec4883b12218c318930ce19b0d,0x11aa3546a8d51a91846a8d51aa24c4e8d51aa3546a8d51aa3546a8d51aa15c6a8930ae3542b8d51aa24c4989d12624c708e10aa3cc2a84d0aa01c2a8f1076391fa,0x463126354498931263546a89312635449461126354498db17224c5c89312636c4989312624c498930ce24c4986712203c4880d0160244880712200c4845d12101a05,0x2318d51aa3546a8931aa24c6a8911aa3540780d015194038028bd020dc,0x8911722445c8911143d4488931211bc5c8b912222a368931224f44846b1222e4488b912211c9e8d48d224c488911762446089112119c5d89118224448847122244488911222444889100a2445c86512224423891172192b5,0x46c8d912224c498db1b224c6c8931b636448893126364498d9124bbc6c89312236c488d91262444989312636c4989312636c238dd1620345680908e4242380308c24a10,0x893126364498d9126364498931265744989112636c4989312624c498931223744880d27a0244890912200c480951210f181,0x4498d512624c6a8d51b224cab8931aa24c498931aa3644989312203c4880d1ce0244847112119c4880312103160,0x224c6a8931aa24c6a8d5126354498d512636c5c89317224c498db12624c498931223f44880d27a0244846b12249c4809712103997,0x1126354498931aa35449893126354498b912624cab8b912624c6a89312266c4880d27a6644846f12200c4809912104176,0x118a298d51aa24c6a8931aa2440780d0151cc03802135048bb,0x891126354488b91222e4488b912224c5c8b912222c1a8931224f4488b91222e44884710e354298931222445d8911822444811d1762446089112211c4889112224448891122244488910762445c86512224423891172192b5] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_432 : SafeN bank3 432 12 := OneRow.joinRows (book := book) (width := 11) safe4 432 [0x893126354498931263546a893126354498b912624cab8b912624c6a89312266c4880d27a664480f712200c4809d12105181,0x1116444458d5116354458d51aa22c458d511615c488d511615c5c88b1722444584711622c4888b01e03c4380d10e0244380710e00c4309f10d061ce,0x88b1a91ca328b88aa2e4438d510e2e45c8871751dc4988710e2e4458b910e0d44388717621c5d88b10e0d44888710e21c45887122244488bb07621c434751222ec238871160d231,0x23546a8d51aa3546a8d51aa3546a8d51aa3546a8d51aa3546a88b17203c5c80d1711e45c84d17201c5c80310e3916b,0x893126354498d51263546a893126354498d512636c5c89317224c498db12624c4989312203c4880d27a0244880712200c480a1121071ad,0x224c498871162445689312224c4883b12619c4883b12619c4388712224c488931220ec498671220ec4986712221c438931220ec4385310e2b449853122244488651220ec488631220ec4883b1220ec4883b1220ea9f,0x8d51aa3546a8d50ce3546a8d51aa3546a8d51aa354498671aa3546a8d51aa24c6a89d1aa3545c89312624c3180f0c6034d18090c601c318030751e9d9,0x44989310e22c488ad1262444989107624c3389107624c3388710e244498911262441d8930ce2441d8930ce244438871262441d8870a621c1a8930a6244488910ca2441d8910c6244238910762441d89108e2441d8910c618ac0,0x2354338d50ce3546a8d51aa354338d51aa19c6a8930ce1946a8670ae1246a8671aa1946a86712619c2384b1aa19c6a8d51aa3546a8671a624c338d51aa3546a8d510e14c6a8d51aa2e4498931262aa73,0x8d51aa3546a8d51aa19c6a8d512619c6a8d51aa3546a8671aa354498671aa3546a8671aa354498d51aa3545c89312624c3180f0c6034678090c658c3180315a00205,0x22e45c8b91aa2e45c8b91723545c8b90e62e45c8b917221cd18b91722ec1a8d517219c5c8b91722e45c8d51722e45d8b91aa21c5c8d5172219c3,0x11aa3546a8d51aa1946a8d51aa19c6a8651aa19c488650ae3546a8d51aa354338d31221946a8d51aa3542b8d51aa15c6a85711614c6a8d51aa354328d50ca2e4488910762444883b12211a52] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_444 : SafeN bank3 444 12 := OneRow.joinRows (book := book) (width := 11) safe4 444 [0x8d50ce354338d51aa3546a8d50ce3546a8d512619c328d50ae354338d50ca354338930ce0ec4a8d50ce3546a8d50ce19c6a8d512619c6a8d50ce3546a8d512214c6a8d51aa2e46189312624a5d,0x8b91862e4618b91722e45c8b917224c618b917630c398b90e62e4618b90c62e46189318611c598b91862ec618c11722e45c8b912630c5c8bb1862e45c8b91262e45d8551a62d45c8931262ec5c89317219a89,0x22e4328b91722e45c8630e66a45c8b9172194488630ad1f45c8b91722e45c8c31722e4488631722ec318b90ce2e45c8b91722445c8bb0e62e42b8b91722ec488bb0c63045c8671222445d8631721944883b1721929f,0x8b91722e45c8b90c62e45c8b917618c2b47d17219c5c8b91722e4618c31722e4488631722ec318a91722e45c8b91222e41d8bb0e634cd58b90ce2e45c8bb1222ec318c11222445d8631721944883b17219289,0x8d51aa3546a8d50ca3546a8651aa19c328491aa354488650ae3546a8d50ce19c6a8d51221946a8d51aa354328d50ae194248d51aa21c298d51aa3545c8911aa1946a86517218c4883b1222425d,0x46a8d51aa3546a8651aa3546a8d517203c5c8051721e45c47f17201c5c92112200108,0x11aa3546a8651aa354328d51aa3546a8651aa3546a8d51aa229a38d51aa354328d51aa2446a8471aa3545c8911222443980f00a034398090e601c39803069201fa,0x8d51aa354328d51aa354328910ca3546a8651aa3546a8d51aa229a48d51aa354328d51aa2446a8471aa3545c8911222443980f00a034394830e601c399ad06a00205,0x46a8d51aa3546a8d51aa3546a8d50ca3546a8d51aa3546a88a68e3546a8d517203c5c80d17203c5c80917201c5c80310e0018c,0x23546a8d51aa3546a8d51aa244328d51aa3546a8d517203c5c8051721e45c48517201c5c9211220013f,0x46a8d51aa3546a8cd1aa3546a8d51aa354328d51aa3546a8d51aa244328d51aa3546a8d517203c5c80f1720345c80917201c5c803122001b8,0x2354338d50ca3546a8d49163546a4891aa3546a89107615c6a8651aa19c6a83b0ad2046a8671220ec1a4871aa19c6a8650ca3546a8d51aa2444a8d51aa3541d8d51aa2441d8d51aa3545c89112224273] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_456 : SafeN bank3 456 12 := OneRow.joinRows (book := book) (width := 11) safe4 456 [0x46a8d50ce3546a8d50ca3546a8d51aa1946a8d512619c6a8d51aa3546a8d517203c5c8051721e45c80917201c5c8031212218c,0x23546a8d51aa354328d51aa1946a8d51aa3546a8d517203c5c8051721e45c48d17201c5c9211212293f,0x11aa3546a8d51aa244328d51aa354328d51aa3546a8d517203c5c8051721e45c48f17201c5c9211220014a,0x11aa3546a8d51aa354338d51aa24c338d51aa3546a8d51aa354498671aa3546a8671aa354498d51aa3545c89312624c3180f0c6034678090c658c3180315a001fa,0x11722e4318b91722e2478b91722e44848d1722ec2a9671722e45c4850e520c5c8908fe2e45d49692924c5c8b91722e44334d1722ea488b91722e45d8911762e41d8911222ec5c8bb1220ea52,0x11722e45c8b91aa18c5c8b90e62e45c8ba9322e45c8b91723545c8b91722e4488b91723545c8d51722414a,0x22e45c8b91723545c8b91723545c8b91722e4398b917222c398b91722ea4d8b91722e45c8d51722e45c8b91222e45c8bb1723545c8d5172241c3,0x23546a8d51aa354328d51aa3546a8d517203c5c8051721e45c49d17201c5c92112200113,0x23546a8d51aa3546a8d51aa3546a8d51aa15c6a8d51aa3546a8930ce3546a8d517203c5c80d17127c5c84d17201c5c80311600197,0x23546a8d51aa1946a8571aa19c6a8571aa3546a88b0ae1546a8650ca3546a8d51aa22c4a8d51aa3546a8571aa22a518d51aa1946a8571aa15c6a8571152846a89d1aa3545c88b11622a47,0x112222c4988b1163542a89112621c6a88b1aa22c458d51152ac4588a9523544888b12224c4589108e354454a711622a528d51262746a88b17222c4588b116229fa,0x23546a8d51aa3546a8d51aa3546a8d51b63546a8d51aa3546a8d517203c5c80d17202c5c84d17201c5c8031152996b] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_468 : SafeN bank3 468 12 := OneRow.joinRows (book := book) (width := 11) safe4 468 [0x11aa3546a8d51aa3546a8d50ca3546a8d51aa3545c8d517203c5c8f317202c5c84d17201c5c8031152a94a,0x44888b12622c458d51aa22c6a89112621c6a88b1aa22c458d511622c1a8d512222c48893116244238d51160d44588b06a354498531aa22c5c88b11622c4588b1722e210,0x22e45c8b917218c5c8731722e45c88b0e62e45d8730a62e45c8631722e45c8b910cd445c8ba95a34c5c8b91721cc5c88b1722ec398a91722e45d88b17618c5c85711622c5d87317215c5d8471160d273,0x45c8b91722e4318b90e62e45c8b91161cc5c8bb0e62e4338b91720ec5c8b91722e4434571722ec1a8b90ce2e45c8b90e62e4458b90e62ec319671722e45d88b17618c5c85711622c5d87317215c5d8551160d294,0x4294b90ad2dc328570ca15c528b496a11c298530a614c294b30a52c2578570ae1cc2b87306a1cc2b83706a15960,0x88712222a6189108e22a60891116244458350aa22a5f8910ca22a5189107621c4888b10e22a5e887115284434bb11615c458351160d4458571160d42b88b11622c4588b0c622c1a88b1160d44583511615a89,0x11aa19c3385f1aa3546a8d51aa19c6a8d51aa24c338651aa19c2b8491aa19c6a8651aa19c6a8670ca1246a8671aa3546a8d51aa354498670763546a8d51aa21c298d51aa3545c89312624a52,0x44983b12622c4889098e24c488931220ec3989107624c3388b1222444989112624c3383b12222c458931152f4294b31262ac454a11160d44889112218c4883b12218c4883b1220ec4883b1220ec4884707531294,0x10aa15c2b8650ae194398650e618c2b8530a61942a8b50ca23c298570ae1cc2b8a90e61cc2b8550ae0c14a,0x1126194494cd1161544885712211c1a4cb1261cc488531261944589112224c488931220ec498671220ec4986712222c458931160d42b8a5126274454bf1160d44889112218c4884712218c4884712211c4884712211c4884708d322d6,0x219c3385699e1943286708e12265856912194338650cd31c4a8670ca15c248570ad3025b89d0ca1943184708e1196b,0x2354338d50ca35432865092354338d50ca15a688d50ce2443283506e3546a8d50ca15c6a8651aa3546a8910ca15c6a8651aa3546a8d51aa2444a8d51aa354328d51aa244238d51aa3545c89112224273] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_480 : SafeN bank3 480 12 := OneRow.joinRows (book := book) (width := 11) safe4 480 [0x46a8d50ae354328571aa15c294cf1aa3546a88b0ae1546a8d49163542b8d50ce3546a8d51aa22c4a8d51aa3546a8571aa22a618d51aa1946a8571aa15c6a8571152fc6a89d1aa3545c88b11622a68,0x8d50ae354328d50ce194248d50ce354328d50ce24c334d3146354338671aa15c6a8d50ce354338d51aa24c334cd1aa3546a8d51aa354498671aa3546a8d51aa2425c8d51aa3545c89312624a5d,0x8d50ce19c6a8d51aa19c6a8d51aa24c338651aa3546a8d51aa354498670762546a8d50ae3541d8d50ca354338d50ca354338930ce0ec4a8d50ce3546a8d51aa21c298d51aa3545c89312624a5d,0x4294df0ad374328570c936c238530a614c298529b214a6b4d50ae15c2b8570e60d42b85706e0d42b8350965e160,0x110e244454e512211c454e312222c4888a0822443288a9522441d88712222c438869c2244454a510e014458571160d44583511615c458571160d41a97911622c4588b11618c4583511622c1a88b06a22c2b88b06a0d2aa,0x8aa9dd3b4238469d636c238db08e5241b4e90760ec5583b1560eca48ab08e0d41a4e713a0d4bc83708e11c2384708e11981,0x11aa3546a1551aa1946a4f71aa11c6a4f51aa3546a88b06a14c6a4f31aa0ec6a4ab1aa0ec6a8d51aa354458951aa354328d506a3541a8569e23544e88b06a0d46a8471aa0d46a8351aa2744583506a5e46a8471aa3544588b11622ad6,0x89307624c458911213ec498911262441d8930ce22c48891126244498910760d1b88930ce2444588b1262441d88b12a0eca488a94a22c1a89112224432891076244318910762441d8910762441d89108e0ea7c8930ce19ab5,0x46a8671aa19c6a8671aa3546a8d50ce3546a8d512619c328d50ae3541d8d50ca354338d50ca354338930ce0ec4a8d51aa3546a8d51aa24c338d50ce3546a8d51aa244298d51aa3545c89312624a68,0x8931253fc458909fa24c488931220ec2b88710e244498911262441d8346e224c3389110e21c4989108e21c1a83b09621a708529b224c558911222443289108e0ec258910c62441d89108e2441d8910762441d8930ce19ab5,0x449893115404488911262442383415222c48891126244498909fa24c338909f624c3389111611c4589312211c454f508d3ac454e30ad3744989d1222444886512211c4886312211c4884712211c4884712211a94,0x222c4889311621a8088b10e1544888b1253fc6a88b1aa22c458d51153dc4588a9ca3544888b12224c4589108e35445155116228208d51262746a88b17222c4588b11622a1b] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_492 : SafeN bank3 492 12 := OneRow.joinRows (book := book) (width := 11) safe4 492 [0x88b12224c488471262444989312140c4989311624c498931202ac498d5126354498d51253bc488d49be3546a89317224c49893126249ad,0x23546a8d4a163546a5091aa3546a8d4a0e3546a8d51aa354455051aa3546a8471aa35448891122244708e11be3cc1a84d06a01c1a8f1069399c3,0x8d51aa3546a8d4a1e3546a8d51aa3546a8d51aa3546a8d51a94146a8d51aa24c4989d12624c708e10763cc2684d07601c1d8f1075431ad,0x23546a8d51aa3546a8d51aa3546a5071aa3546a8d51aa24c4e8d51723845c8f31721345c84d17201c5c8f110d3a16b,0x46a8d51a94446a8d51aa3546a8d51aa3546a892a1e3546a8d51b6352848d51aa3544989312624c238e11be3cc2684d08e01c238f108d3a9b8,0x8d51aa3546a8d4a223546a8d51aa3546a50b1aa3546a8d51723845c8f31721345c51317201c5c8f11153b155,0x23546a8d51aa36c6a8d51aa3546a8d51aa3546a8d517237c5c8e11722045c84d17201c5c8f11253b93f,0x8d51aa354328d51aa1946a8d51aa354328d51aa3546a8d51154546a8d51aa1946a8d50ca2446a8471aa3545c8911222443980f00a034398090e601c398030693c205,0x23546a8d51aa3546a8d51aa3546a8d51aa3528a8d51aa3546a8d51aa2e46a88b17203c5c80d17202c5c84d17201c5c80310d45997,0x23546a8d51aa3546a8d51aa3546a8d51b63546a8d51aa354498671aa3546a8d517203c5c80d17202c5c84d17201c5c80310d3c997,0x8d51a855c6a8d51aa15c6a8d51aa3546a8d51aa3546a8d50ca3546a8d51aa3546a8b917203c5c80d17202c5c84d17201c5c8031153d1ad,0x11aa3546a8d51aa15c6a8d51aa3546a8d50ca3546a8d51aa3545c8d517203c5c8f317202c5c51917201c5c8f11153d976] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_504 : SafeN bank3 504 12 := OneRow.joinRows (book := book) (width := 11) safe4 504 [0x112624a8f88b12147449891126241ff8567fa21c438911262444989107624c3383b1220ec1a89110e21c4989107621a8b83aa1a21c1a85306e24c4e891122244328910762443183aa36244238910762441d89108e2441d8910c618ad6,0x1484498d51aa24c498d512543c498d512636c5c89317224c498db12624c4989312203c4880d0160244880712200c484fd12147197,0x14846a8d51aa24c6a8931aa2440780d01548c038029fd478bb,0x8d51aa1946a8d51aa3546a8d4a40dfc6a8d51aa15c6a8571aa22c6a8571aa3542b8d51aa22c6a1571aa3545c88b11622c0280d0aa02c2a5250aa58c2a802a0133a05,0x11aa3546a8651aa354328d51aa3546a8651aa3546a8d51aa229c08d51aa354328d51aa2446a8471aa3545c8911222443980f00a034398090e601c39803069341fa,0x45c8b90e62e45c8630ae2e439854a4a2e45c8b91761cc2a8b91712345c8b91722e2913831722ea948b90ce2e45c8b90e62e4458b8a322ec398a91722e45d88b17618c5c85711622c5d87317215c5d84711549a94,0x852a5e15a968650ae1942b8370ca0d4238530a614c298528b214c1a52b0ae15c2b8570e60d42b85706e0d42b87306a0d981,0x88712222c1a89108e22a988911162444583512222c1a8910ca22c1a89107621c4888b10e21a2d8911160d44385311615c458351160d44585711615c4583506a0dc4588b11622c458631160d44588b06a22c1a88b0ae22c3188b0a60d2e1,0x44983b12622c48890a6624c488931220ec498671220ec498671162444889312224c4883b068e244986712222c458931220ec458951160d445853122244488651220ec488631220ec4883b1220ec4883b12211c1d84b12218c318930ce19aec,0x224c4988aa6a2444889312211c4986708e244238351162444889312224c4845d12619c4853312619c4888b08e22c4989108e228a988aa6215a9689313a244488910ca244238910c62442389108e2442389108e244238910c618acb,0x88b12224c45886a6a22c6a8d51162e44888b12517c6a88b1aa22c458d511622c1a8d512222c48893116244238d51160d44588b06a354498531aa22c5c88b11622c4588b1722e231,0x88b12224c488471262444989312211c6a8930ce24c4883b12624c4589312624c6a893126244498d5126354498d5122352978d51aa24c5c89312624c498931722e205] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_516 : SafeN bank3 516 12 := OneRow.joinRows (book := book) (width := 11) safe4 516 [0x46a8d51a85b46a8d51de3546a8d512211c6a8d50ae3546a8d51aa354458571aa3546a85712215c6a8571aa35448891122244708e10aa3cc2a84d0aa01c2a8f106a29a10,0x11aa3546a9651aa3546a8931b63546a8d51aa3546a8d51251846a8d51aa36c6a8ef1aa24c6d8d51aa3544989312624c238e11be3cc5684d08e01c238f108e299fa,0x11aa3546a8d51b63546a8d51aa24c2b8d51aa3546a8d51aa3546a8d517237c5c8e11722045c84d17201c5c8f112629976,0x46a8d51aa3546a8ef1aa3546a8d51aa3546a8d51aa15c6a8d51aa3546a8930ce3546a8d517203c5c80d1714dc5c84d17201c5c803116001b8,0x2242318d48a622c4588b1aa3544588b116354458d51163bc5c88b11622c6a88b00a0344380b10d4e44396310e00c430ad10d4d197,0x11162446a88b10d4e45c8b91162e4484651711545c88b12622c458b91162e44583511622c5d88b17622c4888b11622c4588b122244488bb08e22c455271222ec2a88b1160d226,0x45c8b91722e4318b90e62e45c8b91161cc5c8bb0e62e4338b91720ec5c8b91722e44339d1722ec1a8b90ce2e45c8c31721cc5c88b1722ec319671722e45d88b17618c5c85711622c5d87317215c5d8551160d294,0x224c4988b122244238931862444989108e24c488470aa22c4889100e24c618911262423389312224c7589108e22c5688b1262444588b0ae24c4884712211c4884708e244488471222444884712236a73,0x47a8f51ea3d42b9ab1ea2a4318f51e94ec7a8f48d0e847a8a919e3d47a8d30ae1cc2499f0ae15c548570e669160,0x118630c398630c630c238b3186304598c919e33c318c28d4e8c618c11861cc3984715a2a4cf86f08e11c6086308e18976,0x45c8631722e45c8b9172244318b917618c5c8671722e45c87317230c5c8b90c62443146c74a2e45c8b90c62e45c8911722ec398b90ee2e45c8bb1222e4338c31222445d8631721944884717219268,0x45c8c317230c5c8c31722e45c8b917224c618b917630c608b90e62e4678b90c62e46189318611c598b91862ec618c11722e45c8b918624c6146e74e2e45d8c317230c5c8b91262e45d8cf1a54ec5c8931262ec5c89317219ac0] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_528 : SafeN bank3 528 12 := OneRow.joinRows (book := book) (width := 11) safe4 528 [0x224c4988b1222444989108e24c4884712619c4589112224a9e891126242388931222b44986712222c2388b1262444588b15a24c4e89112224432847122244238471222442389108e244238910ca19273,0x8d91b23646c8d912636c6c8931b224c6c8d912655c6c8d9126374498b11262c4738091254f4498031242b955,0x1126354498d912624c6c8931aa24c6d8931aa24c498db126354498930ce24c6c89312203c4880d1ce0244853f12201c488031202c1a2,0x22e2a18b91722e4318731722e43988b0e54e2928b91761cc478b917123c5c8b91722e2393b51722eaa08b90ce2e45c8731721cc5c88b1722ec398a91722e45d88b17618c5c85711622c5d87317215c5d8471162b29f,0x23546a8d51aa3546a8d51aa354338d51aa3522937f1aa3546a8d51720345c80f17202c5c54317258c5c8021660016b,0x8b917218c5c8631722e431872a8e2e4488631722ec318a90622e45c8b90c62e45c8b912218c5c8bb0c615c5c8b91722e4453b91722eaa28b91722e45d8911762e4328911222ec5c8bb12211a5d,0x11aa3546a8651aa3546a8910ca3546a8651aa3546a8d51aa229dd8d51aa354328d51aa2446a8471aa3545c8911222443980f00a48c395470e6284399ad06a281fa,0x46a8d51aa3546a8d51aa3546a8d50ca3546a8d51aa3546a88a7023546a8d517203c5c80d17203c5c80917201c5c80310e0018c,0x4438911162442388b15a244458911160d42a88aa4e2444589107621c4888b10e21aa5854a92244338868ea2444588b1160d44588b06a0d44588b06a22c4588b0c622c1a88b11622c2383509622c2b88b1160d294,0x46a8d51aa354328d50ae14c6a8571aa3546a88b0ae3546a8d5076352a68d50ce3546a83b1aa354433bf1aa3542b8571aa3542b8d50ae354458d51aa15c6a85711611c458351aa3545c88b11622a68,0x45d8bb1762a45d8bb17622c548bb1b22a42a8bb0c615c5d8bb1762ec433c1176362a88bb1b22eaa78bb176364458d91761cc6c8bb15222c458d9176364548bb1b222c1a8d91162a23c,0x8b8aae2e45c8b8a8a2e2a08b91722e4455291722ec2a8b90ce2e47a8b89222e45c8b9172219e34767862e45c8b91706d45c88b1722ec318b90a52445c8b917622c5d8631720d2aa55311622c5d87317214c5d8471160d2b5] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_540 : SafeN bank3 540 12 := OneRow.joinRows (book := book) (width := 11) safe4 540 [0x8bb1762e45d8bb1762e45d8b91aa2ec5d8ba78a2e46a8f51762ec6c5511762e45d49d1762e45d8b91760d45d8b91762e45d88b176229ad,0x8b91722e46a8b917150c5c8b91722e45c8b917555c6a8b91722e41d8b91722e45c8b88a8e0c5c8b91761546a8b90ce2e45c8bb1723545c8d5172219d9,0x11722e45c8b91722e46a8d51722e46a8f51722e45c3c91722e46a8b900a2e45c8b917222c5c8d517219c5c8d51720d45c8d5172229a2,0x11722e45c8b91722e45c8b91aa2e45c8b893a2e45c8b91722e4458731722e45d4ad1722e45c8b87962e46a8b90ce2e45c8bb1723545c8d5172241ce,0x45c8b91722e4238b915a2e45c8b91160d45c8bb0aa2e4338b91720ec5c8b91722e4434791722ec1a8b90ce2e45c8b906a2e4458471722ec318b90a62e45c88b1162ec318b906a22c458bb0e62e42988b06a0d294,0x46a8d51aa3546a8d51aa3546a8d51aa15c6a8d51aa3546a8930ce3546a8d517203c5c80d1715645c84d17201c5c80310e0018c,0x45c8b91722e4318b90e62e45c8b91161cc5c8bb0e62e4338b91720ec5c8b91722e4433cf1722ec1a8b90ce2e4318b91721cc5c88b1722ec318b90ce2e45c8bb1162e42b87311622c5d87317215c5d8551160d294,0x23546a8d51aa3546a8d51aa3546a8d50ce3546a8d51aa24c6a8d517203c5c80d17156c5c85d17201c5c80310e0016b,0x11162444989108e24c488931262405b89312624c498d5126354498d5126354498d5126394488d4aba3546a89317224c49893126249a2,0x23546a8d51aa36c6a8d51aa3546a8d51aa3546a8d517237c5c8e11722045c84d17201c5c8e91263913f,0x4458911262442389312224c4989108e354498671262442389312624c498d5126354498d5126354498d5122352af8d51aa24c5c89312624c498931722e1e4,0x11aa3546a8d51b63546a8d51aa24c2b8d51aa3546a8d51aa3546a8d517237c5c8e11722045c84d17201c5c8e912629976] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3_552 : SafeN bank3 552 6 := OneRow.joinRows (book := book) (width := 11) safe4 552 [0x11aa19c338d51aa354338d51aa354498670ca2946a8d51aa3546a8d512619c1d8951a958c6a5611aa1946a8671aa1946a86712619c1d8951aa3546a8d510e14c6a8d51aa2e46189312624a52,0x8d51aa3546a8d51aa3546a8d51aa352b28d51aa3546a88b17203c5c80b1720345c80917201c5c80310d58155,0x8d51aa3546a8d51aa3546a8d51aa24c6a88b17203c5c80d17202c5c56717201c5c80310d58929,0x23546a8d51aa354338d51aa354498671aa3546a8d51aa3546a8930ce3546a8d51aa354498d51aa3545c89312624c3180f0c6034d18090c601c31803076001ef,0x46a8d51aa3546a8d51aa3546a8d50ca3546a8d51aa3546a88aaca3546a8d517203c5c80d17203c5c80917201c5c80310e0018c,0x22e45c8b91722e45c8d500a2e45c8b917555c5c8b917218c5c8b91722e45c886ace2e45c8bb0aa2e45c8bb1723545c8d517221997] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
theorem safe3 : ∀ i t, bank3 i = some t → ¬Possible full target t := pageAfter (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe c3_0 c3_12) (appendSafe c3_24 c3_36)) (appendSafe (appendSafe c3_48 c3_60) (appendSafe c3_72 c3_84))) (appendSafe (appendSafe (appendSafe c3_96 c3_108) (appendSafe c3_120 c3_132)) (appendSafe (appendSafe c3_144 c3_156) (appendSafe c3_168 c3_180)))) (appendSafe (appendSafe (appendSafe (appendSafe c3_192 c3_204) (appendSafe c3_216 c3_228)) (appendSafe (appendSafe c3_240 c3_252) (appendSafe c3_264 c3_276))) (appendSafe (appendSafe (appendSafe c3_288 c3_300) (appendSafe c3_312 c3_324)) (appendSafe (appendSafe c3_336 c3_348) (appendSafe c3_360 c3_372))))) (appendSafe (appendSafe (appendSafe (appendSafe c3_384 c3_396) (appendSafe c3_408 c3_420)) (appendSafe (appendSafe c3_432 c3_444) (appendSafe c3_456 c3_468))) (appendSafe (appendSafe (appendSafe c3_480 c3_492) (appendSafe c3_504 c3_516)) (appendSafe (appendSafe c3_528 c3_540) c3_552))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2_0 : SafeN bank2 0 12 := OneRow.joinRows (book := book) (width := 11) safe3 0 [0x21000683906a0d0058470680242384906a11c2583503611c1c843086104210070821142184000a1080184106a0e41c83f03e20c1d83d0700041d8350360e41a83706a06c1a83506a0d40d83503606c1a81b06a06a9f,0x4200190720d41a01708e1241a01508e0d42383503611c1c84308404c20845086100088430821080784106a06c1c80106a0e41c83b0720ec1a81b06a06c1a84b0620d41a8350960d40d83506a06a68,0x640c41c83405e210168350720d41c02b06a0e0148350920e42102710a10c1c0240440842183803c074228390720e00d8390720fc1c8010720e41c8390720c41c8050720e4008390360e41f83900a0027e,0x111222c4388b06a21c4688b10e22c438391160d4438391160d44383911611c4388b086224458871122201b88b08621c1c88806a21c1c88908221c4388707221c438390a60fc4383910e0e42983f10e21c4383910e0e44383910e0e44383510e0e44383910e0e44383910e0e44383510e0d443839072003b2,0x44488b10c0fc4584710e22c1a88710a22c4388b10e0e44583510e0e4458351100f44584110e22c2188911621c4488807622c278870722242788706a21c1c8870720d40d88707621c1c83807221c4388707221c4383906a0fc4383910e13c1a81b10e21c4383910e0e44383910e0e44383910e0e44383910e0e3c8,0x88911621c1c88b10c11c4588707222c438351141144383911615c4383911615c43839116224458870722244383511010c4404111613c4383911213c4388707221c1c88f10e0e44384f0720044383907006c4384f10e21c4383510e0d44385310e0e44385510e0e44383907205c4383910e0e4438390700044383906a06c4383906a06c4383906a06c4383906a06c6d,0x22244588609e22c238871160d44388511621c4588707222c2b88707222c2b88809a22c2088711610c4488b10e2244404b11613c4383911213c4383510e0ec4383906a06c4384f072004438390701244384f0760f44383b07621c1c88710e0e44384f10e0e44384f10e21c4385310e0e44385510e0e44383910e0e44383910e0e3ff,0x89308224c23893126224438900aa24c4889312210449867122104498671120e44984712210c498471220d449841122104210531122244889312224c4884112619c2084512210421051122224448931221044484f1100d44984f1222444886512210448863122104488411221044884112210391,0x4200690720d44206706a0e41d8420ca0ec4a8420c41842483908610c208430821082f05c0b6104228430720e42084302e0e44a83803e0e40284308610c3484201e10c1884300a10c0b84312a10c0d8430341602b84108a112c0,0x22444888711622c46891116244458431220ec458431220ec4584312211c4388b1162444589111610c4b06b122104488410841444588710e2444584310e0e4438391221044383910e0e44588b11610c4584311610c458431160d44584311610c4584311610c458431160d44583508606c48841082113a7,0x89308224c2389312622c4889113224c4889312210449867122104498671160e4498411220d4498411220d4498471221042106f1162444889312224c488410f41b44884112619c2084512222c458931221044584f11610c4984f1222444886512210448863122104488411221044884112210391,0x10802384608a110218420830761084007f0921083e83b0081e83c84308210c208420bc1a82d84108a1082504108210c0d0770001d44d0360421040284308610c348430341c83884304a10c0284303610c0084300a1080184108a112d6] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2_12 : SafeN bank2 12 12 := OneRow.joinRows (book := book) (width := 11) safe3 12 [0x8911222244388a1222444589111610c4883b11610c4884711610c4883b11222445891116244488410f41b44584312c174488411162244489111610c4403b1160d44483908606c440231221044588b11610c4584311610c4583508606c4584311610c4584311610c4583511610c4584311610c48841082113bd,0x22484c89308e24c4988910e2404b8931202544989108224c3389108224c338890820e40d89308e2442189308e2442084212624c3384708a2442083503624c3384108a224448911262442389d1221044986712210449867122224448931221044484f1100944984f12224448865122104488631221044884108205c48841122104488410800142b,0x44889110e22c4509d12222c4883b1160d44809b11610c4886511610c4886510e22c4589112211c4e88b0862443288b0862443288b10e21c1c8911160d44383911610c4384f10e0e44884f11622c458351160d44585711610c4587311610c4584311610c4584311610c4584306a06c4584306a06c4584306a06c4584306a06bf4,0x89214624c2389312622c4889014224c4889312210449867122104498671160e4498411220d4498471221041a81b12619c208451221042109f12619c23849116244488470b62444989108224c3389108224c3389108222c458931221044584f11610c4984f122244488651221042001112218c2089f122104488411221044884112210415,0x44889111221c4588512222c2189108e22c4888b0862443288b086244328891122442385b1162444584312219445843122194458891160d44483908606c4489111610c4484f1122144884f11622c4585711610c4587311610c4583511610c458570861a44584306a06c4587306a0c4458430860144584311610c4584311610bf4,0x11202ac48835112244450a912222c4c891116244458431220ec458431220ec458351221044584307029c4884711610c1a81b12213c2084511610c210a512213c2384911210c2088912222c448880f22442788b0862242788b11610c4588b11610c4584f08626c4584308409c4584f11622c4584f11610c4587b11610c4584311610c4584311610c36,0x44488b10e22c5088707222c2388615e22c4388b10c2b44585710e0e44585711210c2088911621c448880f622c278870722242788710e21c1c88710e0e44384f10e0e44384f10e0d44383910e0d44383b10e0e41a81b10e13c1c80110e0e41c01f10e13c1d83d10e21c4384f10e0e44387b10e0e44383910e0e44383910e0e3f4,0x4200b90720d41a0b708e0d42383416a0f8598470920e42184308210c208420fa104518420c6104228350720e41d83514a0e4518380520e40283506a0d41b8350360d4188350360d40d8350360d40d83503606858847092122c0,0x4200be17a0d41a0bb08e0d42383416a0f8598470902b42184308210c20842102104228420ca104028350720e41d8350360e40081b14e0e01583b07a0d41a83506e0d40d8350620d40d8350360d40d8350360d40d847092122c0,0x44889110e22c45835122244238a91160d4488651160d44886510e22c458911162404a88b06a2406088a1062443288b0722443288b10e21c1c8911160d4438391160d44383910e0e44883b11622c458351160d4458571160d4458731160d4458351160d4458351160d44583506a06c4583506a06c4583506a06c4583506a06bf4,0x224c2089308e22c1c89308e2441a89308e2442383503624c338470922442383503624c3384709224c4988b122244238ab12224c4884712619c4884712619c4589112224c48893120214498671220d44986712222c4589312211c458351160d44989d1222444886512211c4886312211c4884712211c4884712211bd3,0xcc1943245683508e0d05d8470920d05b8470902bc4c88418c2704b09010e2640088c0cc154028351083102383b06a05c428011180b41d80506a0d41a83706830c1a83106a0141a81706a0041a80506802a89] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2_24 : SafeN bank2 24 12 := OneRow.joinRows (book := book) (width := 11) safe3 24 [0x224448887116244238ab11624445835122194458351221944388b116214480a111610c480cf11624445089122194458851221944583510e2144583510e0e41a81b10e2444583510e144438851220ec458351160d44585706a0dc458350680544587306a0c44583506a014458351160d44585706a0dc4583506a06c4587306a0c44583506a06c458351160d4458351160d483,0x4438411220d44583506a06c488471160d41c0d112211c4583506a06c4886508e1244583506a06c4886508e124438911160d41d88b15a244458911160d4488651160d4488651162844888712222c438861162442988b06a21c2988b1160d44588b1160d44585306a29c458350680bc4585311622c458571160d4458731160d4458351160d4458351160d44c,0x6988b1160d41d88619222c4388b10c2f44585710e0e44585710e2285488707222c2088911621c4488811a22c218870722240288710e21c1c88710e0e44383910e0e44383910e0d44383910e0d44383b10e0e41a81b10e0e41c80110e0e41c02910e0e41d83d10e21c4385310e0e44385510e0e44383910e0e44383910e0e3f4,0x4458391220d4480db068364498471220e44984712035c1a81b12619c238491203541a81b12619c238491262bc2088b1222406589312224c480bf12619c480b912619c4589112224c4889312023c498671201a44986712222c4589312205c458011140c44980512224448865120064488631220144881712200448805120033f4,0x11262bc200d310e2406689312224c4884112619c4884112619c4488912224c4889312210449867122104498671120e44484312210c498411220d4498411221042108112619c208011221042106312619c2080512222444893122104448011100cc4985b12224448865122104488631221044884112210448841122103de,0x4200e50720d41a0e308e2cc1a84706a06c238341c211c1c84308601c2089f086104210df08210c208b106a06c1c0dd0720ec1a8390720ec1a81b06a06c1a81b0360d41a81b06a0d41a81b06a12a68,0x1ea1cc2a8730621545b8730aa1cc1c0f30e6238788730921543d0ef0f61e8768550f43a87487b11e0743d8450aa2d42a81d0aa0742a8390f61542a88f0721541f81d0720e44781d0aa0fc1c81b07039a7e,0x45c8b91703e45c8631722e42a8b910a2e41a8b917221c1c8b91760e45c8bd1721ec5c8631722e43d8b90f62e43d8b91722243d8b91761ec5c84f1721ec398311721ec3d0dd1721ec2a81d1721ec5d87b12c3dc5c84f0c617c5c87b1721ec5c87b17221c3d88f1761ec5c84f1721ec5c87b10e0e44383910e21c5d87b17213c4383910e0e420,0x41c3985420a1cc598550e60c42a87307040c3988e2021cc3d8070f627c2a87a1fe1543d0fc1f61ec4b87b0aa0742a81d07206c3d0dd11e0740f85503a1541c87b11e0742a8310720e44785507215273,0x10c618c1c8550e4434318730c610885863150424318490f61ec3981d0c627c39863086094318730f61ec3d8430f625c0e87b00a1cc398a908618c2289f08610c548310e61a42181b0e61a252,0x431862232154391170c601c39863084454318a822618c0287b0f61cc1286313e1cc318a904a18c2287304a1e87d87b0f610c3d11112c3a4318450e6094398251522fc2110f08610c548250e61a4218050e61a294,0x22444888910e2288e89100e22c4888b0862443188b0862443188a2362440288911222c2189108222c488910c61ec45843122104458431103f44489111610c4487b1160d44487b08606c440eb1221044584311610c458a90862fc4584308437c458a90862fc4583508606c4584311610c4583511610c4584311610c45843086014458430e61a44584306a06c458430e61a483] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2_36 : SafeN bank2 36 12 := OneRow.joinRows (book := book) (width := 11) safe3 36 [0x118448c618b318630c218550c630c201211863008f8c30f60746189f0c60c46189f08227c0d8c518627c6089f17e1ec3d8631861044f8c318227c6189f0f61ec2087b12c3b461841082304318410c61127e,0x22e4318b90e62e45c8b824a2e45c8c71720ec5c8b911610c5c8bb0862e43b8b90f61cc188b90f618c4f8b90f61540e8b90c622c3d8350622e4318bb0f62a4128b909e18c248b90e61cc5c87b1721ec5c8b91121ec5c8bb0f62e4278b90f62e43d87a1fe2e45c88b1721ec5d87b12c3bc5c84f1721ec5c87b17625c4584311622c5d87b17213c4584317213c57,0x8630c615439873062070938631661cc3183506218c2a8430e601c3111f0e61888d1130c62a08486308a1cc188542021542a8350722387885507e1cc188730622a4648341c218c248b306a0d4548310e60dc1a81b0e60dab5,0x4318630aa1cc398310c62cc398631520c4318490aa10c398070c448439863084454318a821618c02873062150818550aa0d41c81b11c3cc3185f0e60c4398311523241a81b06a0d4548310e60dc1a81b0e60da94,0x218c318550e61cc3183506218c5483103c49c318490aa31c398250c44a43986223845c318a821a18c658730621540e83118a1542a83510a23c5b8630be1cc188730622a46483503618c248b306a0d4548310e60dc1a8050e60dacb,0x22e45c8b90e618c5c8551721cc5c8b910e1545c8bb0aa2e42b8b91704945c85517218c5c8cf17210c5c8b91104645c8bb0722e4668b90aa2e42a8b90aa2e4438b91761545c853172154398311721542a12b1721545c85510e0d45c839176154470f117214c3185f1721545c85517623c4383910e21c5d85517214c4383917214bff,0x22e42a8b90e62e4318730622e4618631662e4398b90c6244318350622e4318bb0c62a4188b90ce18c248b90c618c5c8b917218c5c8c31722e4488631722ec318b90ce2e45c8b90c62e4618b9172244318b917618c5c86717218c5c8731722e4488b91761cc5c86717218c5c863176304480e51222445d86317219448805172193ff,0x22e4318631722e45c86317230c5c8b912218c5c8bb0c62e4338b91722e4318b91862e45c8910c62e45d86317219c5c8551721ec5c8630e60945c8c30c44b45c87317218c488630844545c86317618c5410917219c3184517218c5c1071722e4488b91743d45c86717218c5c863176304488411222445d86317219448841172193ff,0x8402660e41a83426211c1a84706a06c2383503611c2483908610c208430821089784106a06c2084506a0e41c83b06a06c1c83503a0e40283506a0d41a81b06a0c41a81b06a06c0d83506a06c0d83503606a89,0x112624c4388b1204dc4989026a24c338911262441d89310e21c488931220ec4986712224c4888710e14c4985310e24c4884710e0ec4886512214c488911222442383b0962442389101e03c2180d016024218070844bc21833086342d6,0x112624c4388b1204ec4989107624c338911262441d89310e21c4889312224c3189107624c6989110e2442b8870a621c4989107621c4886512214c488911222441d8910ca2441d8910760ec2f89108e2441d89101e03c2180d016024218070844e4218030860032e,0x112624c4589112211c4989112618c4884712615c4589112224c4883b12619c488931204d4498911162442b88b0a622c4989108e22c4886512211c48891122244238910ca2442389108e11c2489108e2442389106a03c0280d0720241a8070684f41a80306a0032e] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2_48 : SafeN bank2 48 12 := OneRow.joinRows (book := book) (width := 11) safe3 48 [0x4498931162444884712619c4889312211c4988b1222444989027624c338911262409b89312222c2388b0ae24c4e88b1262442388b122194488471222444889108e2442384706a03c0280d10a0241a8070684c41a83306a002c0,0x88b12224c4884712624c488351aa24c3389112624c4884712624c49893126354498931aa24c6a8d51263546a89312624c4880512203c48881116024488071204cc4883312200231,0x110e24445835122228a2891116240a188b06a2444583512222c1a89110e244458862822189f8911160d44388b1160d44588b06a22c4585706a22c4588b11622c4588b1160d42388b11615c2383701e03c0280d0720241c80707200c1c81707201302,0x112624c4388b12051c498911262744883b1262441d8930ce21c43891126244498ab1220ec498670aa2444388627e24c488870762441d8870a6244488911220ec488631220ec488910760ec4883b1220ec1d85f01e03c2180d0160242180708600c218170860132e,0x23646c8db1b23644388b1245246c893156364498ab1b221c55835096364498d91262ac6c8db10e21c498d91262ac6c8931b63644988712621c4988712624c4989301e03c2086b0821b4358d708201c208170821aa9f,0x112624c4589112224c6d89108e24c4884712619c4589112224c48892292240a389312211c4986712222c2388a28a24c4888b12211c45857122244238911222443189108e2442384706a03c0280d0160241a80706a00c1a81706a012d6,0x44589112624423893122364498db12624423893126244238d512619c49893126364498931aa24c338d912624c6a8911263545c89312624c4880512203c488811160244880712200c4881712201268,0x8402aa0e41a8342a611c1a84706a06c2383503611c2483908610c201510861042114f082108a684108a0d41c8390760d41c8382960ec1e83506a0d41b81b06a0d40d81b06a0d40d8350360d40d83506e0da89,0x11aa3546a1590c855c6a8671aa3542b8d517a3546a8d51160d46a8d50a6354338d51aa14c6a8d51aa354438531aa3542985706e354298d51aa354298d51163546a8d511622c4588b01e03c3d80d0f602c3d85d0f43743d803072002d6,0x224c49887116240af8930ce240ae89312224c4883b12621c4389107624c338911262ac488931220ec4385312221c4389312221c1d891076244298911222446d8910762444883b01e03c2180d0160242114f08437c2180308456acb,0x2360b18d91b2364488931245846c8931b224c558d9122364498ab08e12c6c8931b224c558471b2244498931b623c6c8931b224c558d91262ac488911b224c4889312624c498ab1ba374208b10822c42180908054420803080042cb,0x112624c4388b1220ec4986712059c498911262441d89310e21c488931b6304488931220ec498ab12211c4385307612c4888710e24c488871221944883b08e12c4884712214c4883b07617c48847122244488db1222444883b01e03c2180d0160242116508601c2180308404b5a] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2_60 : SafeN bank2 60 12 := OneRow.joinRows (book := book) (width := 11) safe3 60 [0x224c4988b122244238930ce2444989108e24c4589112059c49867122248b5891126240ae89312211c458bd12222c2388b1262444589108e244238911222446d8471222444884706a03c0280d10a0241a1530685a41a803068052cb,0x4498931162ac4889108e24c4e891126244238930ce22c4889107624c338911245844889312057c4989108e22c298470962444588b1262444589108e1942489108e2442389108e24423847092244238911222446d8471222444884706a03c0280d0160241a16d06838c1a80306805b70,0x88b12224c488471aa24c3389312211c4989112624c4884712624c498931aa24c498931aa364498931aa24c6a8d912624c4880512203c48881116024481551203944880312006231,0x46a8d51a85cc6a8d42e23546a8351aa3546a16f1160d46a8d50a63546a8d51aa14c6a8d51aa14c438531aa3546a8531aa14c6a8531aa3546a8d511622c4583511622c3988b1c23843d80d0f61343d8070f637c3d8df072002c0,0x22ac328570ca15c718650ae1942384b0ca15c298530a615c2983a2ea14c2b8570ae15c1a8530ae15c3984708e11c0780f00a0340e80903a01c0e803036001ef,0x8d51aa350bb8d50ca3546a8571aa2f46a8d51aa22c1a8d51aa14c6a8531aa354298d51aa3546a8870a63546a8571aa14c6a8d51aa14c6a88b0a61cc6a8d511622c4588b01e03c3d80d0f602c3d84d0f601c3d803072002b5,0x46a8d51a86046a8671aa3542b8d42fe3546a8d510c5f46a8d50a6354338d51aa14c6a8d51aa3546a8651aa14c6a8530a45d46a8531aa3546a8531aa21c298d50a63546a88710c5ec4388701e03c3d80d0f602c3d84d0f601c3d8022f2392ec,0xc289311639c438d510e3544389310e3546a89110e21c4883b12621c438911163544385310e21c4388b10e0d44388711621c0780f1120344480b1121344480711200c4403b11060a3c,0x23546a8571aa3546a1891aa354758d51aa3544883b1aa354298530963546a8d51aa14c291871aa244298471aa354298531aa3546a8d51aa21c298d51aa354298d50a63546a8d5122244488911c23843d8df0f61e43d84d0f601c3d8e908626af7,0x23546a8d431e354338d51aa15c6a18d1aa3546a8863163546a8d50a614c6a8d51aa354438531aa1946a8571aa14c2984b1aa1946a8531aa15c6a85310e14c1d85f1aa14c6a8d51aa14c6a8870a63546a8d510e21c4388701e03c3d80d0f602c3d84d0f601c3d80207a0034f,0x8d51aa350ca8d50ce3546a8471a864c6a8d51aa350c58d50ce3546a83b1aa3546a8d510c5f46a8d50ca3541a8d506a15c258d513a3546a8d506a3544589d1aa0d46a8d511622c4588b01e03c0280d0723b41c84d07201c1c803070642e1,0x23546a8d43323a8cb8d50ce3546a8ef1aa354451931aa350c68d50ce3546a8eb1aa3546a8d51cc5fc6a8d50ca3545e8d517a15c718d513a3546a8bd1a85c46a88b13a1cc6a8d511622c4588b01e03c0280d10a02c4284d10a01c0280310a002f7] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2_72 : SafeN bank2 72 12 := OneRow.joinRows (book := book) (width := 11) safe3 72 [0x11aa3542b8d50ae14c258d51aa15c6a8d50ae148cd8d512215c238d51aa3546a8470ce3546a8ef1aa3546a89108e3546a8571aa3546a8d51aa22c2b8d51aa3542b8d50ae3546a8d5122244488910aa134708e10aa3cc2a84d0aa01c2a8f106a29b02,0x46a8d43463546a8470ca350cc8bc32e3546a8d51146546a8651a863c6a8671aa350c48d51aa3546a1843023546a8571a86842984b1aa1946a8351aa15c6a89d114654238491aa0d46a8d51a85cc6a88b13a3546a8d511622c4588b01e03c0280c33c6740584c1f201c0280207e00370,0x8d51aa354338d51aa19c6a8d51d63546a8d51aa3546a8d51aa3546a8d51a85dc6a8d51aa354298d51aa3546a8d51160d46a8d51aa2e45c80f1720345c80b1706945c84d17201c5c80310e0025d,0x11aa354298d51aa19c6a8d51aa15c6a8d50ee3546a8d51aa22c298d51aa3546a8d43463546a8d51aa3546a8d51aa3546a8d51aa1946a8d51aa2e45c80517203c5c88117202c5c84d17201c5c8031160027e,0x11aa3546a8d51aa3546a8d51aa3546a8d51a863c6a8d50ce3546a8d50a63546a8d51aa3544317d1aa3546a8d51aa2ac6a8d51aa2e45c80f1720345c80f17202c5c84d17201c5c80311200252,0x10806bc1c8350686b42383508e0d40d8470686ac2384907210c21841086104211a9082108d38470920d41c8390760d41c83d03a0e01c83f06a0d41a83506a0c41a81b06a0d40d8350360d41b83503606a7e,0x89312621c4589036224c488931220ec4989107624c3388710e244498911262441d8930ce1544888710e24c488870a6154488911222441d8910c62441d8911220ec4883b1221944883b1220ec2384901e03c2180d0160242180708600c218170846a30d,0x89312622c488911262442389312211c498671162444889312224c481b1126244238930ce2444584711624c4589d0e6244488911222443189108e2444884712211c4886506a03c0280d11a0241a80706a00c1a8170686b2b5,0x11162444989108e24c4889312624423893126244238d512619c4989312624c498d512624c6a8d51722e4498931263544880512203c488811160244880712200c488171206ba26,0x8d51aa350d98d50ce3546a8d50ee3546a8d51262ac6a8d50a6354338d51aa3546a8d51aa354328d50a624c1d8d50a63546a8d50a614c498d50a63546a8b91262ac4989301e03c3d80d0f602c3d80b0f601c3d80308205ab5,0x8d51aa3546a8671aa15c6a8d51aa3d4498571aa3542b8d50ce3546a8d51aa3546a8923663546a8571aa15c6a8651aa15c6a8651aa15c498471aa2746a8d51aa15c2b8d51263546a8d517224c498930aa03c0280d0a86d42a80b0aa01c2a8030760030d,0x8d51aa350e48d51a871c6a8d438a3546a83b1a870c431c11aa354298d51aa3546a8531aa354298d50a6148df8d51aa14c6a8530a621c6a8531aa3546a8651aa14c5c88637a218dd88710e0ec431b901e03c3d80d0f60243d8070f60143d80436e05b0d] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2_84 : SafeN bank2 84 12 := OneRow.joinRows (book := book) (width := 11) safe3 84 [0x4431d310e240e88871aa21c6a88710e2444388639e3546a88710e2ec438d510e14c458d510e14c4889117221c5c88b10e0d44388627e21c4588706a21c4389107621c4883b1162442388710c7340780f1120344480911201c448051120144404111072b18,0x11aa19c6a8651a87746a8d43b63546a1d91aa350eb8d510c7546a8d50a615c248d50a6354328d50ce3542985706e354338870a60ec2f8d50ce354298571aa3546a8531aa14c2b8d510e148e71bf1aa3546a8531aa354438d50a63546a8b910e218a088701e03c3d8050f63dc3d8090f601c3d86a086003b2,0x46a8d51aa15c6a8d50ae3546a8571aa3542b8d50ca3542b8d51aa3546a8571aa3542b8d43aa218e08d51aa3542b8d50ae15c458d506a3546a8d50ca3542b8b911622c1a88b11611c458350aa03c0280d0aa0242a8070aa0142a80507077aec,0x2354338d50ca35432857092354328d50ca194248d50ce3543285706e354338910ca11c248d50ce3546a8d50ca15c6a8d50ca354328d50ca15c6a8910ca3546a8651aa3546a8d50ca350e81c31aa3546a8651aa354488d42de3546a8b9122240a18910e603c3980f00a034398090e601c3987e08a003a7,0x23546a8d50ae3546a8571aa3546a8651a622c2b8d51aa15c6a8d51aa3542b8d51aa350eb88638a3546a8d50ae3546a8570ae22c6a8351aa3546a8d517222c6a8d50ae15c1b88b06a22c4588b0aa03c0280d0aa0242a8070aa0142a803072002f7,0x46a8d51aa15c6a8d50ae3546a8571aa194458571aa3542b8d51aa3546a8571aa3542b8d43b0748e38d51aa3542b8d50ae15c458d42e23546a8d50ca3542b8b9116228a288b11611c458470aa03c0280d0aa0242a8070aa0142a80408e002ec,0x23546a8d50ae3546a8571aa3546a8650ae22c2b8d51aa15c6a8d51aa3542b8d51aa350ed8863923546a8d50ae3546a8570ae3546a8570ae124458d506a3546a8d51aa2e44588b06a22c4588b0aa03c0280d0a87842a8070aa0142a805072002f7,0x46a8d51aa3546a8d51aa3546a8d51aa3546a1dd1aa3546a8571aa3546a8d51aa15c6a8d51aa15c6a8d43c6354431c11aa3546a8d51aa3546a88712624c5c80f1720345c80f1720245c8071720145c80511200294,0x11aa3546a1eb1aa19c6a8d50ae3543b8d51aa354431e91aa354298d50ce3546a8531aa3546a8d51aa14c6a85310e0ec6a8531aa19c338d50a6354438d50a63546a8b910c79c4388701e03c3d80d0f602c3d85d0f43ec3d8023ca05ad6,0x3de24c458e710e354438d510e24c438d51aa244498871220ec6a8870a621c4883b1aa21c2989312621c438d51163544385317221c5c88b10e0d44388711621c0780f1120344480b112174440fd11200c4404b1107b2aa,0x23546a8651aa3546a1f11aa3543b8d51aa3544883b1aa354298570923546a8670ca3546a8530ae0dc6a8910a63546a8530a63546a8d51aa354438531aa3546a8911aa14c6a8d5172244488911fa3f43d8fb0f61e43d8090f43fc3d8f9086002f7,0x11aa3546a8bd1aa19c6a8d50ae3543b8d51aa354431f31aa3546a8530a63546a8d31aa354438531aa3542b8d50a615c248d50ca3542b8d50ae35429887076354298d51aa354298d510e3546a8d517221c4388701e03c3d80d0f602c3d85d0f601c3d80209a0032e] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2_96 : SafeN bank2 96 12 := OneRow.joinRows (book := book) (width := 11) safe3 96 [0x8d51aa3542b8523ee354338d51aa1946a8571aa3546a8d43e6354338d51aa0ec6a8d51aa354431e91aa3542b8d50ae22c238d506a354338671aa15c6a88b1aa0d46a8d517222c4588b0aa03c0280d0aa02c2a85d0a840c2a8030707d2e1,0x2350fd8d51aa354328651aa15c6a8571aa3542b88b0ae0d0fb8d51aa2f46a8671aa350f88d51aa3546a1ee3d63546a8571aa15c2b8491aa15c328491aa15c6a8571aa15c458471aa0d46a8671aa3542b8d51163546a8d517222c4588b0aa03c0280d0a87e42a85d0a84142a80209e0037b,0x11aa3546a8d43f63546a8d51aa3546a8d51aa3546a8bd1aa354338d51aa354298d51aa3546a8d510c7a46a8d51aa24c6a8d51aa3545c80f1720345c80f17202c5c85d17041c5c80311200252,0x23546a8d51aa354838d51aa3546a8d51223546a8d51aa3546a8d51aa3546a8d51723545c8d50a63546a8b91aa2446a8531723545c89120a40c3d80d0f64043d8610f63fc3d06d08618247,0x2354338d50ce3546a8d51aa354338d51aa3546a8571aa19c6a8651aa19c6a8651aa19c6a8d51aa3546a8d512619c6a8d51aa3546a8931aa2ac6a8d517224c498930c603c318050c6184058090c601c318030807f29f,0x2354338d50ce3546a8d51aa3546a8930ce3546a8571aa19c6a8651aa19c6a8651aa19c6a8d51aa3546a8d512619c838d51aa19c6a8d51263546a8d517224c498930c603c318050c6184638090c601c318031320029f,0x8d51aa19c6a8d51aa19c6a8d51aa24c338d50ce354338d50ce3542b8d50a6354328d50ce354328d50ce24c33847092354338d51aa3546a8d51aa24c338d51aa3546a8d51263546a8d517224c498930c603c3180f0c6034058090c601c318030820030d,0x21011822e4588a91422644a0ec212224420590f21d0760110d219086104218410841790b05b084790db8410860590a8e44263910820e41882c2080508610c21869084821032050860910120108601421817086344218050847facb,0x44989310e22c4823b1262411c8930ce2411b8931220ec4988710e2444989107624c3389107624c4888710e14c4985310e24c4883b10e0ec4886512214c488911222441d83a46a2441d83b01e03c2180d016024218070848cc2186b086342ec,0x44989310e22c4823f1262444989d1220ec4989107624c3383b0be21c43891126244498ab12221c431bb1262444383b1220ec4385307617c488911222441d8910c62441d83a47a2441d83b01e03c2180d0160242180708600c21817086012ec,0x11549712d2584ac9512925113a0e92724c4949241d8ab0762ac1d24637a2ac1d2444860ec1d83b0748d46e8dd162034858084824245880240c811ce,0x112624c4388b1209944986712098c4926112224c4883b12621c4389107624c3389107624c558911262441d8870a62441d8863ce21c4989110e0ec4883b12214c4883b1220ec488db0762444883b01e03c2180d0160242125f08443c2180308482302] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2_108 : SafeN bank2 108 12 := OneRow.joinRows (book := book) (width := 11) safe3 108 [0x11549d93a8564e49c13726d13a0e9352690a614c298530a614c298530a499c298530a60ec1d2430760ec708e11be0342684c22201c6f8e8426391ce,0x46a8d51a8a046a8571a89fc6a8571a89f46a8d51aa2193d8d51aa14c6a8531aa14c6a8531aa3546a8d51aa1946a8531aa14c292791aa14c6a8531aa14c6a8531aa14c438530aa3546a88710c9144388701e03c3d80d0f602c3d84d0f601c3d80242a39318,0x224c498871162414389312224c4883b1262441d8930ce21c438911262444989110e21c498870a6154488911222441d8910c62441d83a50a2444883b1220ec4886501e03c2180d0160242180708600c21817084a0a9f,0x2354338d50ae3546a28f1a8a346a8d50ee3546a8d510ca2c6a8d50ca354338d50a6149448d50ce354298531aa3546a8d50a63546a8531aa354438d50a63546a8b910c9244388701e03c3d8050f61e43d8090f601c3d80243205acb,0x23546a8d51aa15c6a2931aa19c6a8771aa3546a8865223546a8530a63546a8d51aa3546a8d50a6354438d50a6354328d50a6354298d50a621c1d8d50a63546a8b910c92c4388701e03c3d80d0f602c3d80b0f601c3d80243605acb,0x11aa19c6a8671a8a5c6a8571aa19c322951aa19c6a8651aa19c6a8671aa3546a8d50ce3546a8d50ce24c3383b1aa3546a8d51aa3546a8d51aa354498d44d23546a8b9124934498930c603c3180f0c6034058090c601c3180244205ad6,0x219c332a654a191518670ca1994828b0ca19c328670c87a0e08ab074a814f8650ca18c1d29d0760ec0780f00a0340580822a01c02802534a61c3,0x11262495888b120abc4989112624c3383b10e21c4889312224c4888710e24c4883b10c9ec1d26b1220ec43853074ab44889112218c4883b07493c488631220ec1d2ab1220ec4883b1220ec4883b01e03c2180d0160242180708600c21223084aa302,0x46a8671aa19c6a8670a617c6a8671aa19c3285f1aa19c49867074acc6a8671aa3546a8d51aa19c6a8d50ce194498671aa19c6a8d51aa3546a8671aa3546a8d51aa24c6a89d1aa3545c89313a24c4e8930c603c3180f0c6034058090c601c3187f07605b18,0x11aa3546a8d51aa1946a8d50ce194488651aa3546a8d51aa3546a8671aa1946a8671aa3546a1c51aa3541d8d50a62446a26d1aa3546a8651aa1945c8904a2244482371220ec482b50e603c3980d016024398070e600c3980444a05ad6,0x46a8671aa19c6a2b71aa19c6a8651aa19c4986707617c6a8671aa3546a8d51aa19c328d51aa24c338d51aa3546a8d51aa3546a8d51aa354498d44de3546a8b9124984498930c603c3180f0c6034058090c601c3180244e05ac0,0x8670ccb11618650ccab9518670ee1dc32866582194338650ecaf8e387650c9f1388650ca1895e2ba47c8ec0780f00a0340580857201c02802452059d9] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2_120 : SafeN bank2 120 12 := OneRow.joinRows (book := book) (width := 11) safe3 120 [0x23546a8d51aa354338651aa354488651aa3546a8d50ca354338d50ca354338645963546a8d50ca3543b8d50ca354298650be3546a8911a89cc6a8651aa1945c86312098c6a8651aa1945c863120b24488910e603c3980d18e024391170e4b1c3980245605b23,0x8d50ce3542b8d50ae1942f8d50ce3542b85259e3543388b0ae0ec2f8d50ae3546a8d459a19c6a2c31aa3546a88a54a3546a8571aa3546a8d51aa3546a8571aa354458d50ae3546a8b91149644588b0aa02c0780f0aa0342a8090aa01c2a80245a05b0d,0x8d51aa351668671a8b146a8d51a8ac1538d51aa351468d4526354332d90be3546a8d51aa3546a8d4392354438d44fe354328d45ae3541d8d50a621c1d8d45aa3546a8b910c96c4388701e03c0280d016029692d023201c0280245e05ae1,0x8d50a63542b8d50ce1916d8d50ce354328d50ce354338671aa3546a8671aa3546a8930ce3546a8d451e3546a8671aa3546a8d51aa354498d44ee3546a8b9124974498930c60143180f0c6014058090c601c3180246205ab5,0x11aa19c338d51aa354338d51aa354498671aa19c6a8d51aa3546a8d51a8a4c6a8531aa1946a8671aa1946a86712619c1d2dd1aa19c6a8d51aa354498d51563546a8b91262ac498930c603c3180d0c603c058090c601c3180308205ad6,0x420304604c017f2fc5f4be41d8425ee0ec0b2f45e60ec242f05de10c208430821097684108a1842106f21a108f61cb08210c0b1831c8ba9742e65ca1041e84308610c348422b610c122e25c210c0d84302e10c688430361096f84304a092ec,0x44889111221c4531712222c4888b0862441d88b0862418a88a6262441d88911222c4888b1222442084311610c1c05d1162244489111610c4417911610c44311084c3c4430d09cc2c4884111622c4584311610c4584311610c2130911610c2130711610c4584311610c4584311610c4584311610c45843086093c8,0x89312621c4589121e24c4831d12619c4831b1262441d89310e21c488931220ec4986712211c4989107624c4888710e15c4985310e24c4883b10e244328910a6244488911220ec4883b07617c488471220ec1d89101e03c2180d01602421807084c642186b08600339,0x8aa6460d42384664236c238db08e12c6d8350760ec5583b1560e98f8ab08e0d41a89d08e0d42384708e12c2384708e12c6e8dd162034858090364240d8030341c205,0x44989310e22c483251262444989107624c4e89107624c6d88710e2444989112624c5585312221c438931220ec4317b12211c4383507612c488911220ec4883b1220ec4883b12211c4883b1ba3742180d2160242190908600c21073084c22ec,0x8aa65ccb42b84665636c238db08e12c6d8530a614c298530a60e9948530a614c293270a611c258530a614c2384708e11c708e11be0342684d03601c0d8e903626a05,0x224c493351162419989312224c4883b1262744883b12636c4388712224c4889312614c2989110e219988931220ec438531222444883b1220ec4883b12211c1d84b1220ec4883b12211c4883b1c23842180d09a134218070863a421075084c3af7] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2_132 : SafeN bank2 132 12 := OneRow.joinRows (book := book) (width := 11) safe3 132 [0x11aa3546a3371aa1946a8351aa15c6a8bd1aa3546a88b06a3546a8531aa14c6a8531aa14c6a8d51aa354438531aa354328d50a63542985706e3542988b0a611c248d50a6354298d50a6354298d50a622c298551aa14c6a8d511622c4588b01e03c3d80d0f602c3d84d0f601c3d80307200386,0x67622c4388b1ce21c6a8871aa21c4388710e3546a89110e21c4333912621c4883b1aa21c2989110e21c498871221546a8870a621c4885510e21c4388b10e0d44388711621c0780f1120344480b1121344480711200c44077110c42d6,0x224c458d510e39c438d510e3544889310e2199e89310e2441d8d512619c4388710e3546a88710e3544385310e3544385317221c5c89110e0ec4388712221c0780f112014448791120244480711200c44079110bba9f,0x222c438931ce21c6a8871aa21c438d51aa21c438d51163544385312221c4889310e2441d8d510e14c4589108e3544385317221c5c88b10e0d44388711621c0780f1120344480b11202c4480711200c4407b110bc29f,0x44989310e22c4989067e24c488931262441d8d512619c4989312624c4883b1aa24c4883b1aa354498d5126354498db17224c5c89312636c4989312624c4880f12203c4880d0160244880712200c4807f120c5294,0x893124d144589068624c488931220ec4986710e21c4889312224c4883b12619c4888710e24c4883b10c5f44884710e14c1d84b122244488631220ec4886312211c1d84b1220ec4883b12211c4883b01e03c2180d0160242180708600c21081084d030d,0x46a8671aa19c6a3471aa19c6a8670ca17c6a8671aa1946a8671aa3546a8d51aa19c6a8d51aa24c338d51aa3546a8d51aa3546a8d51aa354498d513a3546a8b9126274498930c603c3180f0c6034058090c601c3180307605ac0,0x893124d3c4589069a24c488931220ec4986707621c438911262444989107624c3383b12221c438931220ec43853074d2c4884710e0d41d84b122244488631220ec4886312211c1d84b1220ec4883b12211c4883b1220ec1d2dd12211c1d84901e03c2180d0160242180708600c21349084bdb91,0x8911262ec488d5122354498911263546a88712221c488d5122354488471222445c8911722444884712224448891120c6c488910762444883b122244238911222f44580f1160344480911601c4580311601445083114be2b5,0x112624c4389312224c49891076354498671262441d8d512619c498d9126354498d51aa354498d5126354498db17224c5c89312636c4989312624c4880f12203c4880d10e0244880712200c48085120bea7e,0x224c4935d2222444989069a24c3389068624c338e71ce2444935b12224c4986720e244733583a624c481b11cc5fc488471ce2f19932b12224448863120d5c48863122119aa35312051c4813712211c4890f01e03c0280d016021a880700a0084808662cbf323,0x1126364488d51223544889312224c483611aa354488e712221c4883b122354488d512211c48891172244318911205745c8910c6244488471222445c8910c62444883b1722443189112211c488911222444580f116034898091144744535f11600c45089114bfb2e] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2_144 : SafeN bank2 144 12 := OneRow.joinRows (book := book) (width := 11) safe3 144 [0x89311622c4883b12622c4336312622c4883b1aa24c3388b1220ec6a88b0ca22c49911116354458d51163546a88b116354458571223544585717222c5c89111611c4588b12222c4380b01e03c4380d10e0244380710e00c4308b10cc02e1,0x88b124d71a78d468a354438871263541d8d51aa21c438d51163544383512221c4889310e2441d8d510cd9c4589108e3544383517221c5c88b10e0d44388711621c0780f1120344480b110d944480711200c4408d110c0ab5,0x221c45893120da44989112624c4883b1aa24c3389312624c498d51263546a8931aa354498d51263544932f17224c5c893124c8c4989312624c4880512203c488050160244880712200c4808f120c1273,0x219c338cd0ae194718670ca19c1d36d0ce14c298650ce1943383b0be19c328530a614c1d8530ca1943183b0760ec0780f04a0345b80904a01c128026d6001ef,0x89312621c4589115a24c488931220ec498671220ec4986710e21c4889312224c4883b12619c4883b12619c4888710e24c4883b10e14c4884710e14c4889112218c4883b12218c488471220ec4883b12211c4883b01e03c2180d11a0242180708600c21093084dbb39,0x46a8671aa19c6a8d51aa3546a8671aa354338d51aa19c2b8491aa19c6a8651aa19c49867074db46a8671aa3546a8d51aa19c698930ce3546a8d51aa354498d51563546a8b912624c558930c603c318050c61b4058090c601c3186b080dc2ec,0x46a8d50ce3546a8d51aa354338d512619c6a8d50ce15c248d51aa354498671aa3546a8d51aa354338d512619c6a8d51aa3546a8931aa3546a8b912624c558930c603c319150c61b48a8d70c601c3191412a00294,0x8d50ce199b98d50ce3546a8d51aa354338d512619c6a8d50ce15c248d50ce354328d50ce24c338ad1c6354338d51aa3546a8671aa19c698930ce3546a8d50ce3546a8931aa3546a8b9126248a48930c603c318050c61b4058090c601c3186a12e0030d,0x23546a8d51aa3546a8d51aa3542b8d51aa3542b8d51aa19c6a8d51aa21c668d51aa3546a8d51aa3546a8d51aa3546a8931aa21c5c80f1720145c86d17202c5c37517201c5c86b11200247,0x23546a8671aa3546a8670c8dcc6a8d51aa3d4498671aa354338d50ce3542b8d50a6354328d50ce354328d50ce24c3383a6da354338d51aa3546a8d51aa24c338d51aa3546a8d51263546a8d517224c498930c603c3180f0c6034058090c601c3180213200323,0x23546a8d51aa354328d51aa354338d50ca354338d51aa3546a8d50ce34c488651aa3546a8d50ae3546a8571aa15c488d50763546a8d50ca354328b91222444883b12211c4883b0e603c3980d0aa024398070e600c39805084ddacb,0x46a8671aa19c6a8571aa1946a8670ca1246a8671aa1946a86712619c238491aa19c6a8671aa3542b8d51aa19c6a8671aa1946a8930ce354338d51aa3546a8d51aa24c338d51aa3546a8d51263546a8d517224c498930c603c3180f0c6034398090c601c3180213600344] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2_156 : SafeN bank2 156 12 := OneRow.joinRows (book := book) (width := 11) safe3 156 [0x23546a8671aa19c2b8491aa354338d512619c6a8d51aa3546a8d50ce3546a8671aa24c338d51aa3546a8d512619c6a8d51aa3546a8931aa3546a8b912624c6d8930c61fc3180f0c646c399190c601c3187f07645a9f,0x23546a8d51aa3546a8671aa1946a8671221946a8d51aa3546a8d50ce34c488651aa3546a8651aa15c6a8d50ae3542b8911aa3546a8651aa1946a8651722444889112211c488470e603c3980d0aa024398070e600c3980413a002cb,0x11aa19c6a8671aa3546a8d51aa19c6a8d51aa3542b8d50ce354328d50ce24c33847092354338d51aa354338671aa354498671aa354338d51aa354498d51563546a8b91262ac498930c603c318050c6014058090c448431803080de2d6,0x11aa19c6a8671aa3546a8d51aa354498671aa3542b8d50ce354328d50ce24c33847092354338d51aa354338d51aa354498671aa354338d50ce3546a8931aa3546a8b91262ac498930c603c318050c6014638090c4dec31802142002d6,0x11aa354338d506a3546a8671aa19c6a8651aa24c338d51aa19c6a8671aa15c6a8531aa19c328491aa19c6a8651aa19c4986708e1246a8671aa3546a8671aa3546a8930ce3546a8671aa3546a8931aa3546a8b912458c498930c603c3180f0c6034058090c448c318021460035a,0x8630c633c2a87316e18c39863084dfc318a86fa18c2487b0f61cc318b31661cc3184304a18c5482503e1cc3d87b0f610c3d89703a47c8e8630be1cc398a90862a4128bf08610c548310e61a4218050e60da89,0x11aa3546a8d51aa1946a8d50ca354338650923546a8d51aa354338671aa354488651aa3546a8d50ca3542b8650923546a8911aa0ec6a8d51722446a8651aa1945c86312211c488910e603c3980d19e024398070e4dfc39803084e02d6,0x2354338d50ca3546a8d47063546a8771aa3546a8910763546a8651aa19c6a8530ae0dc6a8671aa194328d51aa3546a8870a63546a8d50a63546a8911aa14c6a8d51722444889101e03c3d8050f61e43d8090f601c3d803086002cb,0xe243285670e1942b8e30ca15c3283470a1942b8370a614c298570a4cf1448530ae15c1b8570ae0d4291870ae15c3983506a0d40780f00a0340e80903a01c0e80214e0021b,0x2351c68d50ca3546a8d47163546a8771aa3546a8910763546a8571aa14c4885306a0dc6a8531aa194328d51aa3546a8870a63546a8d50a63546a8911aa14c6a8d51722444889101e03c3d8050f61e43d8090f601c3d803086002cb,0x46a8671aa1946a8d51a8e4c6a8d47223546a8d51aa1946a8671aa0ec2b3851aa19c4883b08e1246a83b1aa194328d51aa3546a8865163546a8d50763546a8911aa0ec6a8d51722444889101e03c2180500a1e42180908601c21803084e3aec,0x46a8d50763546a8671aa3546a8d50a63546a8d50a63546a8910763546a8d51aa3546a8d51aa3546a8d51aa1946a8d512619c6a8d51aa3546a8d51aa24c5c80f17203c5c8051721e45c80917201c5c87f12200294] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2_168 : SafeN bank2 168 12 := OneRow.joinRows (book := book) (width := 11) safe3 168 [0x11aa19c663971aa1946a8d51a8e546a8d51aa241c88d51aa1946a8771aa1dc2b8e31aa19c4887708e1246a8671aa194328d51aa3546a8e70ee3546a8d50ee3546a8911aa3ac6a8d51722444889101e03c6380518e1e46380918e01c0280313200302,0x23546a8651aa3546a3951aa3546a8907263546a8d51a8e2c2b3871aa241c18d51aa1946a8d51aa3546a88651a3546a8d50763546a8911aa0ec6a8d51722444889101e03c0280500a1e1cd39824a01c029201520029f,0x23546a8d51aa3546a8d51aa3546a8571aa354458571aa3546a8d51aa3546a8d51aa354488d51aa3546a8d51223545c80f1720145c87917202c5c39d17201c5c8031160021b,0x11aa354338d51aa1946a8d50a63546a8d50ee3546a8d51aa244298d51aa354338d51aa3546a8d51aa3546a8d51aa1946a8d512619c6a8d51aa3546a28f1aa3545c80517203c5c8051723dc5c80917201c5c803122002aa,0x8d51aa3546a8d51aa3546a8d51aa351c48d51aa24c338d51aa3546a8d51aa354328d51aa3546a8d51aa219458d51aa3545c80f1720145c87917203c5c80917201c5c80311200231,0x23546a8671aa354338d50ce191cb8d51aa354498671aa354338d50ce3542b8d50a6354328d50ce354328d50ce24c33847092354338d51aa3546a8d51aa24c338d51aa3546a8d51263546a8d517224c498930c603c3180f0c6034058090c601c3180215600323,0x8d51aa19c6a8d51aa3546a8cd1aa3546a8d51a8e346a8d512619c6a8d51aa3546a39f1aa3546a8d51aa3544883b1aa3546a8d51aa3545c80f1720145c80f1721e45c80917201c5c8031220025d,0x8d51aa351d08d50ce3546a8571aa2f46a8d51aa22c1a8d51aa14c6a8671aa354298d51aa3546a8870a63546a8571aa14c6a8651aa14c6a8571aa14c6a8d51aa14c6a88b0a63546a8d511622c4588b01e03c3d80d0f602c3d84d0f601c3d8030720030d,0x46a8d51aa354328d50ae354338d50ae3546a8d51aa194328d51aa3546a8865223546a8d51aa15c6a88b1a8ea46a8651aa15c6a8571aa15c458471a8e9c6a8d517222c4588b0aa03c0280d0aa02c2a80b0aa01c2a802748e8ac0,0x89111624c458d51aa244498871aa21c6a88b116354458d511614c4888b12224c4589108e35445835116244238d511614c5c88b17222c4588b11622c4380f1120344380b10e02c4380710e00c430ad10ceaa89,0x46a8d51aa354328d50ae354338d51aa22c2b8d51aa194328d51aa3546a8e70ee3546a8d50ae3542b8d51163546a8651aa15c6a8571aa15c458471aa2f46a8d517222c4588b0aa03c6380d0aa02c2a80b0aa01c2a80215e002c0,0x11aa3546a8d50ca3542b8d51aa354458571aa3546a8651aa3546a8d510ca4c6a8d51aa3542b8d51163546a8651aa15c6a8571aa15c458471aa0d46a8d517222c4588b0aa03c0280d0aa02c2a3ad0aa01c2a803072002aa] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2_180 : SafeN bank2 180 12 := OneRow.joinRows (book := book) (width := 11) safe3 180 [0x11aa354328d50ca3546a8650ae0dc6a8910ca3546a8d51aa1946a8d50ca3546a8d51221946a8d51aa3546a88b0ae3546a8d50ca3546a8911aa15c6a8d5172244488910e62843980f0aa48c398090e628439803142282aa,0x23546a8d51aa3546a8671aa3546a8d51aa3546a8d50ca3546a8571aa354338d51aa3546a8d510ca446a8d51aa3546a8d51263545c80f1720345c80f17202c5c80b17201c5c80311200247,0x8d51aa3546a8651aa15c6a8671aa15c6a8d51aa22c2b8d51aa3541d8d50ae354338d51aa3546a88668e3546a8d51aa15c6a88b1aa15c6a8651aa15c6a8571aa15c458471aa0d46a8d517222c4588b0aa03c0280d0aa02c2a3af0aa01c2a8030720030d,0x8d51aa19c6a8671aa19c6a8d51aa19c6a8d51aa24c338d51aa3546a8d51aa354498671aa19c6a8571aa14c6a8651aa19c6a8651aa19c4986707617c6a8671aa3546a8d51263546a8d517224c498930c603c3180d0c603c058090c601c318030820030d,0x788f09e03bf06cef424837090eec513b8744e39c03786ecdc1db89476a0d8fa1df078ec9d883d06e0dc1881b03606976,0x2101ec3d706a0d1ea84706a11c1a0b507c2c9d284308610421841084f4c203d1084f3c2080506a0e41c83b06a06c1c3cd034f2c1c3c907cf1c1d83d06a0d41a83706a06c1a83106a06c1a81b06a06c1a81b06a06a9f,0x22a9f23e308e119f08db08e369ef83b0762ac1d8ab074f745584706a0d1ed89d08e11c2384708e11c708e11be3cc2684d03601c0d8f1034f29c3,0x8d51aa350ca8d50ca351f78d508e351f68d51aa3546a3eb1aa0ec6a3a91aa0ec6a8d51aa354433e91aa354328d506a3541a8567ce3544e8d508e3541a8d506a3544e88b06a11c6a8d511622c4588b01e03c0280d07202c1c84d07201c1c803070f330d,0x11aa19c6a8671aa19c6a8d51aa354338d51aa3546a8571aa0ec6a8651aa19c6a8651aa19c6a8d51aa3546a8d512619c1d8d51aa3546a8931aa2ac6a8d517224c498930c603c318050c6204058090c601c31803080f42aa,0x4498927ea22c483f31262444988710e2444989112624c3383b12221c438931220ec433e9074f744884710e0d41d84b122244488631220ec4886312211c1d84b1220ec4883b12211c4883b01e03c2180d0160242180708600c213d3084fc2ec,0x10ce19c2b3f70ca19433856722194338650ccfc9518670ca15c248570ae119f63e10ca1943184708e11c1880f00a0340580906201c188027a8ef1ce,0x46a8671aa1946a8650ca1246a8671aa1942b3f91aa19c6a8d51aa1942b8d50ca3546a8d51aa1946a8d51aa3546a88a54a3546a8d50ca3546a8911aa11c6a8d5172244488910e602c3980f00a034398090e601c39803068efac0] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2_192 : SafeN bank2 192 12 := OneRow.joinRows (book := book) (width := 11) safe3 192 [0x8d51aa15c6a8650ae3542b8527ee3546a8d51aa351c98d50ae354338d51aa3546a3f454e3546a8d51aa15c6a88b1a8fbc6a8651aa15c6a8571aa15c458471a86546a8d517222c4588b0aa03c0280d0aa02c2a3fb0aa01c2a8027acf02e1,0x11aa15c6a8651aa19c328491aa19c6a8651aa19c6a8670ce3542b8d51aa19c6a8671aa3546a8d51aa3546a8d512619c6a8d51aa3546a8931a8f946a8d517224c498930c60143180f0c6204398090c601c318027b0f0aaa,0x2354338671aa3546a8671aa3546a8d51aa3546a8d51aa24c338d50ce3542b8d5076354328d50ce354328d50ce24c3383a5ba354338d51aa3546a8931aa2ac6a8d517224c498930c603c3180d0c603c058090c601c31803080f12cb,0x108101a0283506900c2383508e0d40d8470920dc1a81b07ceac2184308210c20842692100fe842802104228350720e41d8350360e0c88387fe0f9fe83b07a0d41a83506e0d40d8350620d40d8350360d40d8350360d40d8350620c2d6,0x8aa8186842b84681636c238db08e12c6d8530a614c298530a60e9a58530a614c294090a611c258530a614c2384708e11c708e11be3cc2684d03601c0d8f103629a05,0x11aa3546a40f1aa1946a8351aa15c6a8bd1aa3546a88b06a3546a8531aa14c6a8531aa14c6a8d51aa354438531aa354328d50a63542985706e3542988b0a611c248d50a6354298d50a6354298d50a622c298471aa14c6a8d511622c4588b01e03c3d80d0f602c3d84d0f601c3d80307200386,0x89312622a0889112224c4986708e22c488911262444989069a24c3389068624c3389111611c4589312211c4519312211c458bd08d02c4889112218c4884712218c4884712211c4884712211c4884706a03c0280d0160241a80706a00c1a0bb06900b0d,0x11162444988b10d0446a8d512222c4934f1a8d146a88b116354458d51160d44888b12224c4589108e35445835116244238d511503c5c88b17222c4588b11622c4380f00a0344380b10d04c4380710e00c430bd10d012aa,0x88b12224c488471262444989312211c6a8930ce24c4988b12624c6a893126354498d5126354498d51250345c89317224c4989312624c4880512203c488811160244880712200c480bf12101a5d,0x219c338570ca194248670ca19c238490ce15c1d8650ce1943383a56619c328570ae15c238350ca1943184708e11c1880f00a0340580906201c18803036001ef,0x8d51aa19c6a8671aa19c6a8d51aa19c6a8d51aa24c338d51aa3546a8d51aa3547a8930ce3546a8571aa14c6a8651aa19c6a8651aa19c49867074acc6a8671aa3546a8d51263546a8d517224c498930c603c3180d0c603c058090c601c318030820030d,0x46a8671aa19c6a8671aa3546a8d50ce3546a8d512619c6a8d50ae354298d50ca354338d50ca354338930ce0ec2f8d50ce3546a8d51aa19c6a8d31aa24c338d51aa3546a8d51263546a8d517224c498930c603c318050c62043d8090c601c3180218200318] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2_204 : SafeN bank2 204 12 := OneRow.joinRows (book := book) (width := 11) safe3 204 [0x8d51aa3546a8651aa15c6a8671aa15c6a8d51aa22c2b8d51aa3541d8d50ae354338d51aa3546a88656e3546a8d51a63542b8d51163546a8651aa15c6a8571aa15c458471aa0d46a8d517222c4588b0aa03c0280d0aa02c2a4150aa01c2a8030720030d,0x8d51aa19c6a8671aa19c6a8d51aa19c6a8d51aa24c338d51aa3546a8d51a63546a8930ce3546a8571aa14c6a8651aa19c6a8651aa19c4986707617c6a8671aa3546a8d51263546a8d517224c498930c603c3180d0c603c058090c601c318030820030d,0x10c618c2a8730e618c1a8310c62a41881e24e1546387316e18a0f8730c4d415c863151074318cb0e60c42a8b706106c2a85506a214478b72490643185f0e60c4398311523241a41706a0d4548310e60dc1a8050e60daaa,0x4498931162444884712619c4889312211c4988b122242128930ce2444942312224c483571262442388b17a2444584711624c4888b12211c48847122244488db08e2444884706a03c0280d10a0241a42106905c1a80306830ac0,0x4338670ae1943286708e124338770ee194338650ccd615f8670ae15c238bd0ca1943184708e11c188fd1f60345b80906106c1892618a001b8,0x11aa19c6a8671aa19c6a8d51aa3546a8930ce3546a8571aa1dc6a8651aa19c4986708e1246a8671aa3546a8670ca3546a867126199ad2c11aa354338d50ce3546a8931aa3546a8b912508c498930c603c318050c6014638090c507c3180218e00302,0x46a8671aa1946a8650ae38c6a867122194238491aa19c6a8d51aa1942b8d51aa244328d51aa1946a8d51aa3546a9105863546a8d50ca3546a8911aa3bc6a8d5172244488910e602c3980f00a034398090e601c3980315a002c0,0x46a4291aa354328571aa3542b88b0ad041fb8d51aa351ca8d50ae354338d51aa3546a35c58a3546a8d50ae3542b8d51163546a8651aa15c6a8571aa15c458471aa2f46a8d517222c4588b0aa03c0280d0aa02c2a4270aa01c2a802192002ec,0x46a8571aa1946a8651aa19c4986708e1246a8671aa19c338d51aa3546a8930ce3546a8d51aa3546a8d512619c6a8d51aa19c6a8d51263546a8d517224c498930c60143180f0c6204398090c601c3180219600294,0x8d50ce19c6a4291aa354328d512619c6a8d51aa3546a8671aa354498671aa3542b8d51d6354328d50ce354328d50ce24c33342546354338d51aa19c6a8d51263546a8d517224c498930c603c3180d0c603c058090c601c3180219a002e1,0x8630c61543987306218c598310e618c1a8310c62a41881f0aa31c398b70c4dec398626bcb1c318a904a18c658730621545b8550aa0d44288f03a4948e8630be1cc188730622a4648342d22a4188c906a0d4548310e60dc1a81b0e60dae1,0x8d50ce354338d50ce3546a8d51aa19c6a8d51aa24c338d51aa15c6a8531aa19c328491aa19c6a8651aa19c4986708e1246a8671aa3546a8670ca3546a8d50ce24c333605963546a8671aa3546a8931aa3546a8b91245ac498930c603c318050c6014638090c44a43180219e00365] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2_216 : SafeN bank2 216 12 := OneRow.joinRows (book := book) (width := 11) safe3 216 [0x11aa354328d50ca3546a8650ad0b46a8910ca3546a8d51aa1946a8d51aa244328d51aa1946a8d51aa3546a88a59a3546a8d50ca3546a8911aa11c6a8d5172244488910e62843980f00a48c3942b0e6284398f106a282aa,0x46a8d51aa354338d51aa352178d51aa24c338d51aa3546a8d51aa3546a8d51aa354328d51aa3546a8d51aa229528d51aa3545c80b17203c5c80d17203c5c80917201c5c80310e0023c,0x10bc3285685a1942b8e30ca15c328347f21942b8370a614c298570a4d89678530ae15c1b8570ae0d42919b0ae15c3983506a0d40780f00a0340e80903a01c0e8021a20021b,0x43b0e61543942b16a152138730aa1ca093fb0e623c0e9290a8e71cc8cf086151ba3645a210a1c4370e61242a8550a87842a83907223c024350aa1544783911e0c42a4330720e44781b0aa0fc1c81b0710c289,0x45c8b91721cc2a8b90aa2e45c8b910e1545c8bb0aa13c128b9170e6c5c8551710fc5c8b91722e4442d31722ea1e8b90ae2e45c8b90aa2e4438b9176154478051721545c8551721545c85510e0e45c8391722e45d8871761545c85310e21c5d85517214c5d83910e0e344,0x8d51aa352078d50ce3546a8471aa2f46a8d51aa22c1a8d51a910c6a8671aa3541d8d51aa3546a8866ce3546a8571aa14c6a8651aa0d46a8571aa14c6a8d51aa0d46a88b13a3546a8d511622c4588b01e03c0280d0711041c84d07201c1c8030720030d,0x8d51aa3542b8d50ce3546a8651aa15c6a8d51aa22c2b8d51a911c6a8671aa3541d8d51aa3546a8865ae3546a8571aa15c6a8571aa15c458471aa0d46a8671aa3542b8d51163546a8d517222c4588b0aa03c0280d0a91142a85d0a84ac2a8030720030d,0x11aa3546a8d51aa3546a8d51aa351cf8d51aa3546a8d511615c6a8d51aa3546a8651aa3516c8d51aa3546a8d51263545c80f1720145c8f717202c5c43f17201c5c80311600226,0x8d51aa3546a8d51a90a46a8d51aa3546a8671aa3546a8d50763546a8571aa354338d51aa3546a8d4688a9c6a8d51aa3546a8d51263545c80f1720345c80f17202c5c43b17201c5c8021a60025d,0x8d51aa354338d51aa354498671aa3546a8d51aa19c6a8d512619c6a8d51aa3546a8d51aa24c338d51aa3546a8d51263546a8d517224c498930c6014318050c603c9592b0c64ac318030824aa5d,0x46a8d51aa19c6a8d51aa24c338d51aa3546a8671aa19c6a8d512619c6a8d51aa3546a8d51aa24c338d51aa3546a8d51263546a8d517224c498930c64d43180f0c64cc399310c64bc3192d15e00268,0x8d50ae354328d50ce194248d50ce354328d50ce354338671aa3546a8671aa3546a8930ce3546a8d51aa3546a8d512619c6a8d51aa3546a8931a912c6a8d517224c498930c60143180f0c6204398090c601c3180289205ab5] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2_228 : SafeN bank2 228 10 := OneRow.joinRows (book := book) (width := 11) safe3 228 [0x4458911262442389312224c6a8930ce24c49893126354498d5126354498d5126354498d512513c5c89317224c4989312624c4880512203c488811160244880712200c480d71211323c,0x10ce19c2b8650ca124338650ce11c248670ae1dc328670ca199b42db0ce1942b8490ae15c238770ca1943184708e11c1880f00a0345b80906201c188021b2001fa,0x8d50ae354328d50ca354338930ce11c248d50ce354338671aa3546a8671aa3546a8930ce3546a8d51aa3546a8d512619c6a8d51aa19c6a8d51263546a8d517224c498930c60143180f0c6204398090c601c318021b6002b5,0x8d50ce354338d51aa3546a8d50ce3546a8d512619c6a8d50ce354338d50ae354338d50ca354338d50ca354338d51aa3546a8d51aa24c338d51aa3546a8d51263546a8d517224c498930c603c3180f0c6034218090c601c31803082002e1,0x46a8670ce3546a8d50ce3546a8d51aa3546a8d51aa3546a4551a914c6a8651aa19c6a8651aa19c6a8d51aa354498d51563546a8b91262ac498930c603c3180d0c603c058090c601c3180308114268,0x11aa19c6a8671aa3546a8d51aa19c6a8d50ce354498671aa354338d50ce35433857092354338d50ca354338930ce0ea2b8d50ce3546a8d51aa354338d512619c6a8d51aa3546a8931aa3546a8b912624c558930c603c3180f0c6034058090c601c3186b0820032e,0x46a8671aa19c6a8d51aa3546a8671aa3546a8930ce3546a8671aa19c6a8571aa19c6a8651aa19c4986708e1246a8671aa3546a8671aa3546a8930ce3546a8671aa3546a8931aa3546a8b91262ac498930c603c3180f0c6034218090c44b43180308200318,0x8d50ce354328d51aa3541d8d51aa3ac6a8d51aa2441d8d51aa19c6a8531aa1946a8671aa14c2b8371aa19c4885308e1246a8671aa1946a8d51aa3546a8870a63546a8d50a63546a8911aa14c6a8d51722444889101e03c3d80b0f60343d8090f601c3d80308600339,0x11aa3546a8d51aa3546a8d51aa3546a8d51a91646a8d512619c6a8d51aa3546a8651aa3546a8d51aa21a298d51aa3545c80f17202c5c80d17203c5c80917201c5c80311200226,0x23546a8d51aa3546a8d51aa354328d51aa3546a8d510d1546a8d51aa3546a8d51263545c80f1720345c80f17202c5c45b17201c5c803112001c3] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
theorem safe2 : ∀ i t, bank2 i = some t → ¬Possible full target t := pageAfter (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe c2_0 c2_12) (appendSafe c2_24 c2_36)) (appendSafe (appendSafe c2_48 c2_60) (appendSafe c2_72 c2_84))) (appendSafe (appendSafe (appendSafe c2_96 c2_108) (appendSafe c2_120 c2_132)) (appendSafe (appendSafe c2_144 c2_156) (appendSafe c2_168 c2_180)))) (appendSafe (appendSafe c2_192 c2_204) (appendSafe c2_216 c2_228)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1_0 : SafeN bank1 0 12 := OneRow.joinRows (book := book) (width := 11) safe2 0 [0xe01b0340640c01702c05606c0a0290360040a027036010120220400780e01a0300580a800024040078050280300581902a0580480000c0140c80502a0540a81302800c0a81102a0140a81702a0040a8050280029f,0xac1502981d0381441880703a0c40a04f0620782683100a0a02582f00e0a82482f0541182282b05810c1580503a044140410520a40a03f04c0f41282303a0440e81103e0840a03b02a0540f81103a04c0a80503a04aaa,0x108018c1c835068184238340be11c2483508e0d40d84707210c21841084174238450861042105b0820d41c83907e0ec1e8390760d40d83906a0dc1a81b06a0d41a8350360d40d81b01e03c0280d0160240a8070281640a83302a002d6,0x8400da0e41a8340d611c1a8470960d40d84706a06c2384907210c21841086100348420ce1041a81b0821141a8390701941d8350720d40d83907e0d41a83506a0d4188350360d40d81b01e03c0280d0160240a80702a00c0a81702a012e1,0x10801f41c8350681ec238490681e42383508e0d40d84707210c21077082114218400ea10c208420e61041a81b0701c41a8390720ec1a83906a06c1a81b06a0d41a84b0360d41a81b01e03c0280d0160240a06f0280ec0a80302800ad6,0x2604b09412614c248390a42442808f06a0e41a83811a0d42708b09e1142784e11213c2784f09c2184284f09e0dc2707109c20c1f08109e0f42784f09c1fc2783907a0742784f0720e41c83901e03c0280d01602c0584c07e01c02802012002f7,0x21005083906a0d04f84706a11c1a81b08e0d40d8470920e42184308210c2084213a1041a81b0821141a8390720ec1c83d03a0d41a83506a0d4188350360d41a81b06a06c1a83701e03c0280d0160240a80702a00c0a81702826acb,0x42d8570a42942b8490a615c298590ae14c2b83b07a15c2983f09e1142984f09e13c2984f08028c2785306e14c1f83b03613c1e8530a614c1f83f07613c298530aa0ec1d83b01e03c0280d05202c1480b05201c14803032002c0,0xb70ae1485a8570a42cc2b85216215c2981b0ac2bc1c0ad0ae14c1f84f09e13c2983f09e14c1f84e1542a05384f0a614c1f85307e0fc1c84e0fe14c2985306e14c1f8550720e03283907206c1c81b01e03c0280d05202414807052014148040160030d,0xc50ae1486185709214c2b8370a61642b8530ae0e06085709c2fc278450a61385e84f09e14c270ba17213c2983f0a60fc1c81b09c1c42985f0be14c1f85307213c298530aa0e41c83901e03c0280d05202c1485d0501041480201a002e1,0x86619a19c248670ce10c2986419619c328670803243384f07e19c2286506e19c2286506e19c2284f09e194338650ce104220c70ca13c2784f08213c328650c61042084101e03c158050561840580905601c1580202a002b5,0x7c0f61e83c8780ee1d83a8740e61c8388700df0d2114348450d02e0530a21b83686c8690d20906b0d41a43440780f00a0340580808a01c0280219e059e4] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1_12 : SafeN bank1 12 12 := OneRow.joinRows (book := book) (width := 11) safe2 12 [0x10804909112023c4708d1190761088b83a22a108891110904388684308210c2084108831c210ba1521042109c10c2142181a2144208310508610c218250841cc218250860688110108419c2105b08606c210ff01e03c0280d0160202380700a0080c0161f83eb2e,0x10cc4cc338490ce198988530c84bc3386425a19c2012b0ce13c2283f0e219c228650d219c228410884a09386708a13c278650ce1942486f0821143386509e13c2784109e194328630821003484101e03c158050561b40580905601c1586a03600302,0x10ca194298570ac4ec328570c84e42b8370c84dc211350ca14c278570ca1942486f0861a4328570a614c1f8530a60fc2983f08613c2b8570ae0dc2b8370e610c2184308606c2181b01e03c1780d0520241780705e00c1780403a002d6,0x4331410ce1243386708614c3213f0ce1943384027a19c2783f0ce114328370ce114208450361c43384509e13c328490921943384108a19c3284509e13c2784109e194328630801d42084101e03c15805056014058090541241580203e002ec,0x10ca1943b8530ae164328570d2194248570ca108a286509e13c3284909215c328430d21942b84f0ae0dc2783f0d21c42784f08613c2b8570e610c2b8370ae1a43982508606c2184301e03c1780d0ea0241780705c50c17802042002d6,0x15c2b614c1b1582ac550a98530f85441d84229e108a683b09e0dc2784509c52c1f14909e114211470361c42784509e1a43484f09e13c2710c1be13c2784e17a13c2784309c2242784f0f610c2184301e03c0280500a1e40580809601c028020460030d,0x2d615c298562d2148b3857092148b28570a6158b11610ae13c3486909e13c2984e21c384278530a614c1f85307213c298370a60fc2983f0a60fc1c81b09c57c298530f60e41c83901e03c0280d05202c1480b05201c1480204a002d6,0x2198b7867092158b6867092194248370e219c2486506e19c248670ce15c3286509219c3286708e1241b857076194338650ce0e88a8670ca15c2b85708e0d4328650c611c2384706203c1880f00a0340580906201c18803036002cb,0x184304600bf8362fa1241b8482c0530a213c2684a8bd0e42f20d8600ad07a068bb17506e0dc1881b03606c0780f00a0340580809e01c028022e45c1d9,0x42019031e0d41a18d08e0d4238470920d8b18430861042184108445c200c908444c2084506a0e41c83b06a06c1c08d06a06c1c18b0346241a83506a0c41a81b06a0c41a81b06a06c1a81b06a06c1a81b01e03c0280d0160240a80702a00c0a02902861b18,0x4331950ce1242b84907e1c4338490ca1241b8710ce1242384903464c338490ce19c2b8650ca124338650920dc238490ce158a78650ce1909c8670743a4338650ae15c2b84706a1943286308e11c2584706203c1880f00a0340580906201c1887f03600318,0x10ca194298570ae0dc328650920dc1a8370ca14c218570ca15c3212d0ae0dc321962303ac328570a6148588530a606c2983f06a0e42b8570ae0dc2b8370e60d41a83506a06c1a81b03a03c0280d0160240e80703a00c0e804056002d6] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1_24 : SafeN bank1 24 7 := OneRow.joinRows (book := book) (width := 11) safe2 24 [0x2198cd867092158cc8670921941b86709211c2481b0e219c248670ce15c328650920dc3286708e12433857076194338650cc468768670ca15c2b85708e0d4328650c611c2384706203c1880f00a0340580906201c1880205a002cb,0x1aa350698d2837090630be8482c85442c1a22744b88e0ee1960dc2c1a01661604f08f06e0dc1819e0d41840780f00a0340580833a01c0280205e001d9,0x2194328530ae194248370ae1941a8370ca14c3e8570b21909f8570d2190d78570c8478788650ae0dc298590ae0dc2983f06e1c42985306a1442b8370ae0dc398310681e42b8370ae0dc3983106a06c1a83503a03c0280d0ea0240e0510386b40e80206200323,0x214c2286506e15c1b8370e21942485706e0f8da8650920d41b81b0e2194241b30ca158d885f0ac694328570ca0d0bf8650ac5a4298530a615c291201e614c2b85706e15c2b8350a42442b8570e60d41a83503a02c0780f00a0340e80903a01c0e80206600323,0x38215c2b1b10be148d38570a6158c71810ae148aa1530a4598df8450ee10c291302443d4218530a61485a8530720e4298370a46f42981b0a60fc1c81b0706ec298530aa0e41c83901e03c0280d016028dc1b60a601c0280206a002d6,0x42b83f0ca0dc321cd06c72c338490ca0fc3384839071c0d8710ce124331c438615c3286435219c3286632060c338562ae194338650cc4907b8670ca15c2b85614025c328650c41f03606300a0140780f00a204058080aa01c0280206e002ec,0x10cc710e11c0366190d58670ca19c201850cc5a8ac8650ce194338401f2198ed1663b075c328690cc754328370cc74c201d0224394331cf0c83105b85b080264328650c61042084101e03c0280d01e03c058080ae01c02802072002d6] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
theorem safe1 : ∀ i t, bank1 i = some t → ¬Possible full target t := pageAfter (appendSafe (appendSafe c1_0 c1_12) c1_24)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0_0 : SafeN bank0 0 1 := OneRow.joinRows (book := book) (width := 11) safe1 0 [0xf01d03806c0d01903005c0b01502804c0901102003c0700d01802c054090120200380600b02604c0800800c0140780f00a0340580800601c02802002001ef] (by
  repeat' first | exact True.intro | refine And.intro (by decide +kernel) ?_)
theorem safe0 : ∀ i t, bank0 i = some t → ¬Possible full target t := pageAfter c0_0
theorem exclude : ¬Possible full target (MorningSuffix.rootState 10 2) := safe0 0 _ (by decide +kernel)
end B10
end Tables
namespace MorningSuffix
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem floor13 (s : Nat) (ok : HasCircuitSize 6 (fun x : Fin 6 → Bool => target.testBit (tableIndex x)) s) : 13 ≤ s := by
  obtain ⟨C,fan,size,eval⟩ := ok
  have sampleTarget : ∀ r : Fin 64, target.testBit (tableIndex (fun i : Fin 6 => r.val.testBit i.val)) = target.testBit r.val := by decide
  have rep (i : Fin 64) : C.eval (sample i) = target.testBit i.val := (eval _).trans (sampleTarget i)
  obtain ⟨b,u,total,run⟩ := initial fan rep
  have bound := checked_chain_bound (r := 24) (xs := [56,60,61]) run (by decide)
  have two : successiveDrops target 24 [56,60,61] = 2 := by decide
  rw [two] at bound
  have hnot : 2 ≤ u := by
    by_contra! small
    have h : u = 0 ∨ u = 1 := by omega
    rcases h with rfl|rfl <;> simp_all
  have cap := Fused.possibleCard (s := rootState b u) ⟨b,u,le_rfl,le_rfl,run⟩
  change roots.toFinset.card ≤ b+1 at cap
  have hcard : roots.toFinset.card = 6 := by decide
  by_contra! low
  have cases : b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · exact Tables.B5.exclude ⟨5,u,le_rfl,by change u ≤ 7; omega,run⟩
  · exact Tables.B6.exclude ⟨6,u,le_rfl,by change u ≤ 6; omega,run⟩
  · exact Tables.B7.exclude ⟨7,u,le_rfl,by change u ≤ 5; omega,run⟩
  · exact Tables.B8.exclude ⟨8,u,le_rfl,by change u ≤ 4; omega,run⟩
  · exact Tables.B9.exclude ⟨9,u,le_rfl,by change u ≤ 3; omega,run⟩
  · exact Tables.B10.exclude ⟨10,u,le_rfl,by change u ≤ 2; omega,run⟩
end MorningSuffix
end PEqualNP.Outside.V_meta_133832__k13
namespace PEqualNP.Outside.V_meta_133832__k13
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[⟨.and, [4, 0]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [7, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.not, [10]⟩, ⟨.or, [2, 12]⟩, ⟨.and, [11, 13]⟩, ⟨.and, [5, 7]⟩, ⟨.not, [15]⟩, ⟨.and, [4, 16]⟩, ⟨.or, [14, 17]⟩], 18⟩
def fn (x : Fin 6 → Bool) := (15626911199923260416 : Nat).testBit (tableIndex x)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem upper13 : HasCircuitSize 6 fn 13 := ⟨witness, by simp [witness, FanInTwo], by decide, by decide +kernel⟩
end PEqualNP.Outside.V_meta_133832__k13
theorem PEqualNP.Outside.V_meta_133832__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15626911199923260416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15626911199923260416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t := ⟨PEqualNP.Outside.V_meta_133832__k13.upper13, PEqualNP.Outside.V_meta_133832__k13.MorningSuffix.floor13⟩
