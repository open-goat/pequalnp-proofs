import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_625_aux

abbrev Bits (n : ℕ) := Fin n → Bool
abbrev Signal (n : ℕ) := Bits n → Bool

def constant {n : ℕ} (b : Bool) : Signal n := fun _ => b
def readInput {n : ℕ} (i : Fin n) : Signal n := fun x => x i
def wireNot {n : ℕ} (a : Signal n) : Signal n := fun x => !a x
def wireAnd {n : ℕ} (a b : Signal n) : Signal n := fun x => a x && b x
def wireOr {n : ℕ} (a b : Signal n) : Signal n := fun x => a x || b x

def Atom {n : ℕ} (f : Signal n) : Prop :=
  (∃ b, f = constant b) ∨ ∃ i, f = readInput i

def Available {n : ℕ} (gs : List (Signal n)) (f : Signal n) : Prop :=
  Atom f ∨ f ∈ gs

def GateStep {n : ℕ} (gs : List (Signal n)) (f : Signal n) : Prop :=
  Available gs f ∨
  (∃ a, Available gs a ∧ f = wireNot a) ∨
  (∃ a b, Available gs a ∧ Available gs b ∧ (f = wireAnd a b ∨ f = wireOr a b))

def Built {n : ℕ} : List (Signal n) → Prop
  | [] => True
  | f :: gs => Built gs ∧ GateStep gs f

theorem available_cons {n : ℕ} {gs : List (Signal n)} {f : Signal n}
    (h : Available gs f) (g : Signal n) : Available (g :: gs) f :=
  h.imp_right (List.mem_cons_of_mem g)

theorem constant_available {n : ℕ} (gs : List (Signal n)) (b : Bool) :
    Available gs (constant b) := Or.inl (Or.inl ⟨b, rfl⟩)

def restrictAt {n : ℕ} (i : Fin n) (f : Signal n) : Signal n :=
  fun x => f (Function.update x i false)

def Stable {n : ℕ} (i : Fin n) (f : Signal n) : Prop :=
  restrictAt i f = f

theorem restrictAt_read_eq {n : ℕ} (i : Fin n) :
    restrictAt i (readInput i) = constant false := by
  funext x
  simp [restrictAt, readInput, constant]

theorem restrictAt_read_ne {n : ℕ} {i j : Fin n} (h : j ≠ i) :
    restrictAt i (readInput j) = readInput j := by
  funext x
  simp [restrictAt, readInput, Function.update_of_ne h]

theorem restrictAt_atom {n : ℕ} (i : Fin n) {f : Signal n} (hf : Atom f) :
    Atom (restrictAt i f) := by
  rcases hf with ⟨b, rfl⟩ | ⟨j, rfl⟩
  · exact Or.inl ⟨b, rfl⟩
  · by_cases h : j = i
    · subst j
      rw [restrictAt_read_eq]
      exact Or.inl ⟨false, rfl⟩
    · rw [restrictAt_read_ne h]
      exact Or.inr ⟨j, rfl⟩

theorem restrictAt_available {n : ℕ} (i : Fin n) {gs hs : List (Signal n)}
    (h : ∀ g ∈ gs, Available hs (restrictAt i g)) {f : Signal n} (hf : Available gs f) :
    Available hs (restrictAt i f) := by
  rcases hf with hat | hmem
  · exact Or.inl (restrictAt_atom i hat)
  · exact h f hmem

theorem restrictAt_gateStep {n : ℕ} (i : Fin n) {gs hs : List (Signal n)}
    (h : ∀ g ∈ gs, Available hs (restrictAt i g)) {f : Signal n} (hf : GateStep gs f) :
    GateStep hs (restrictAt i f) := by
  rcases hf with ha | ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, rfl | rfl⟩
  · exact Or.inl (restrictAt_available i h ha)
  · exact Or.inr (Or.inl ⟨_, restrictAt_available i h ha, rfl⟩)
  · exact Or.inr (Or.inr ⟨_, _, restrictAt_available i h ha, restrictAt_available i h hb,
      Or.inl rfl⟩)
  · exact Or.inr (Or.inr ⟨_, _, restrictAt_available i h ha, restrictAt_available i h hb,
      Or.inr rfl⟩)

theorem available_unstable_eq_input {n : ℕ} {i : Fin n} {gs : List (Signal n)}
    (h : ∀ g ∈ gs, Stable i g) {f : Signal n} (hf : Available gs f) (hd : ¬ Stable i f) :
    f = readInput i := by
  rcases hf with (⟨b, rfl⟩ | ⟨j, rfl⟩) | hm
  · exact (hd rfl).elim
  · by_cases hj : j = i
    · subst j
      rfl
    · exact (hd (restrictAt_read_ne hj)).elim
  · exact (hd (h f hm)).elim

theorem stable_not {n : ℕ} {i : Fin n} {f : Signal n} (h : Stable i f) :
    Stable i (wireNot f) := congrArg wireNot h

theorem stable_and {n : ℕ} {i : Fin n} {f g : Signal n} (hf : Stable i f) (hg : Stable i g) :
    Stable i (wireAnd f g) := congrArg₂ wireAnd hf hg

theorem stable_or {n : ℕ} {i : Fin n} {f g : Signal n} (hf : Stable i f) (hg : Stable i g) :
    Stable i (wireOr f g) := congrArg₂ wireOr hf hg

theorem unstable_step_restrict_available {n : ℕ} {i : Fin n} {gs ts : List (Signal n)}
    (hs : ∀ g ∈ gs, Stable i g) (ht : ∀ g ∈ gs, Available ts (restrictAt i g))
    {f : Signal n} (hstep : GateStep gs f) (hd : ¬ Stable i f) :
    Available ts (restrictAt i f) := by
  rcases hstep with ha | ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, rfl | rfl⟩
  · exact restrictAt_available i ht ha
  · have hread := available_unstable_eq_input hs ha (fun h => hd (stable_not h))
    have hr : restrictAt i (wireNot a) = constant true := by
      rw [hread]
      funext x
      simp [restrictAt, wireNot, readInput, constant]
    exact hr ▸ constant_available ts true
  · by_cases hsa : Stable i a
    · have hread := available_unstable_eq_input hs hb (fun h => hd (stable_and hsa h))
      have hr : restrictAt i (wireAnd a b) = constant false := by
        rw [hread]
        funext x
        simp [restrictAt, wireAnd, readInput, constant]
      exact hr ▸ constant_available ts false
    · have hread := available_unstable_eq_input hs ha hsa
      have hr : restrictAt i (wireAnd a b) = constant false := by
        rw [hread]
        funext x
        simp [restrictAt, wireAnd, readInput, constant]
      exact hr ▸ constant_available ts false
  · by_cases hsa : Stable i a
    · have hread := available_unstable_eq_input hs hb (fun h => hd (stable_or hsa h))
      have hr : restrictAt i (wireOr a b) = restrictAt i a := by
        rw [hread]
        funext x
        simp [restrictAt, wireOr, readInput]
      exact hr ▸ restrictAt_available i ht ha
    · have hread := available_unstable_eq_input hs ha hsa
      have hr : restrictAt i (wireOr a b) = restrictAt i b := by
        rw [hread]
        funext x
        simp [restrictAt, wireOr, readInput]
      exact hr ▸ restrictAt_available i ht hb

theorem restrict_built {n : ℕ} (i : Fin n) (gs : List (Signal n)) (hg : Built gs) :
    ∃ hs : List (Signal n),
      Built hs ∧ hs.length ≤ gs.length ∧ (∀ g ∈ gs, Available hs (restrictAt i g)) ∧
        (hs.length < gs.length ∨ ∀ g ∈ gs, Stable i g) := by
  induction gs with
  | nil => exact ⟨[], trivial, Nat.le_refl _, by simp, Or.inr (by simp)⟩
  | cons g gs ih =>
      obtain ⟨hs, hb, hle, hov, hsave⟩ := ih hg.1
      have hadd : Built (restrictAt i g :: hs) := ⟨hb, restrictAt_gateStep i hov hg.2⟩
      have hcov : ∀ f ∈ g :: gs, Available (restrictAt i g :: hs) (restrictAt i f) := by
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hm
        · exact Or.inr List.mem_cons_self
        · exact available_cons (hov f hm) _
      rcases hsave with hshort | hstill
      · exact ⟨_, hadd, by simpa using hle, hcov, Or.inl (by simpa using hshort)⟩
      · by_cases hstable : Stable i g
        · refine ⟨_, hadd, by simpa using hle, hcov, Or.inr ?_⟩
          intro f hf
          rcases List.mem_cons.mp hf with rfl | hm
          · exact hstable
          · exact hstill f hm
        · refine ⟨hs, hb, by simpa using Nat.le_succ_of_le hle, ?_,
            Or.inl (by simpa using Nat.lt_succ_of_le hle)⟩
          intro f hf
          rcases List.mem_cons.mp hf with rfl | hm
          · exact unstable_step_restrict_available hstill hov hg.2 hstable
          · exact hov f hm

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def executableGate {n : ℕ} (g : Gate) (ws : List (Signal n)) : Signal n :=
  fun x => g.op.eval (g.inputs.map fun j => (ws.getD j (constant false)) x)

def signalWires {n : ℕ} (gs : List Gate) (ws : List (Signal n)) : List (Signal n) :=
  gs.foldl (fun w g => w ++ [executableGate g w]) ws

theorem signal_getD_map {n : ℕ} (ws : List (Signal n)) (x : Bits n) (i : ℕ) :
    (ws.map fun w => w x).getD i false = (ws.getD i (constant false)) x := by
  by_cases h : i < ws.length
  · have hm : i < (ws.map fun w => w x).length := by simpa using h
    rw [List.getD_eq_getElem _ _ hm, List.getD_eq_getElem _ _ h, List.getElem_map]
  · have hm : (ws.map fun w => w x).length ≤ i := by simpa using Nat.le_of_not_gt h
    rw [List.getD_eq_default _ _ hm, List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    rfl

theorem signalWires_evaluated {n : ℕ} (gs : List Gate) (ws : List (Signal n)) (x : Bits n) :
    ((signalWires gs ws).map fun w => w x) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (ws.map fun w => w x) := by
  induction gs generalizing ws with
  | nil => rfl
  | cons g gs ih =>
      change (signalWires gs (ws ++ [executableGate g ws])).map (fun w => w x) = _
      rw [ih]
      simp only [List.foldl_cons, List.map_append, List.map_cons, List.map_nil, executableGate,
        signal_getD_map]

theorem getD_available {n : ℕ} {ws prog : List (Signal n)}
    (hw : ∀ w ∈ ws, Available prog w) (i : ℕ) :
    Available prog (ws.getD i (constant false)) := by
  by_cases h : i < ws.length
  · rw [List.getD_eq_getElem _ _ h]
    exact hw _ (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact constant_available _ _

theorem executableGate_step {n : ℕ} {ws prog : List (Signal n)}
    (hw : ∀ w ∈ ws, Available prog w) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    GateStep prog (executableGate g ws) := by
  have ha := getD_available hw
  obtain ⟨op, inputs⟩ := g
  rcases hg with ⟨hop, hf⟩
  have hb : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not := by simpa using hop
  rcases hb with rfl | rfl | rfl
  · cases inputs with
    | nil => exact Or.inl (constant_available _ true)
    | cons i inputs =>
        cases inputs with
        | nil =>
            left
            have heq : executableGate ⟨.and, [i]⟩ ws = ws.getD i (constant false) := by
              funext x
              simp [executableGate, GateOp.eval]
            exact heq.symm ▸ ha i
        | cons j inputs =>
            cases inputs with
            | nil =>
                refine Or.inr (Or.inr ⟨_, _, ha i, ha j, Or.inl ?_⟩)
                funext x
                simp [executableGate, GateOp.eval, wireAnd]
            | cons k inputs => simp at hf
  · cases inputs with
    | nil => exact Or.inl (constant_available _ false)
    | cons i inputs =>
        cases inputs with
        | nil =>
            left
            have heq : executableGate ⟨.or, [i]⟩ ws = ws.getD i (constant false) := by
              funext x
              simp [executableGate, GateOp.eval]
            exact heq.symm ▸ ha i
        | cons j inputs =>
            cases inputs with
            | nil =>
                refine Or.inr (Or.inr ⟨_, _, ha i, ha j, Or.inr ?_⟩)
                funext x
                simp [executableGate, GateOp.eval, wireOr]
            | cons k inputs => simp at hf
  · cases inputs with
    | nil => exact Or.inl (constant_available _ true)
    | cons i inputs =>
        exact Or.inr (Or.inl ⟨_, ha i, rfl⟩)

theorem signalWires_build {n : ℕ} (gs : List Gate)
    (hf : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
      g.inputs.length ≤ 2) (ws prog : List (Signal n))
    (hprog : Built prog) (hws : ∀ w ∈ ws, Available prog w) :
    ∃ qs : List (Signal n), Built qs ∧ qs.length = prog.length + gs.length ∧
      ∀ w ∈ signalWires gs ws, Available qs w := by
  induction gs generalizing ws prog with
  | nil => exact ⟨prog, hprog, by simp, hws⟩
  | cons g gs ih =>
      let w := executableGate g ws
      have hb : Built (w :: prog) := ⟨hprog, executableGate_step hws g (hf g List.mem_cons_self)⟩
      have ha : ∀ f ∈ ws ++ [w], Available (w :: prog) f := by
        intro f hm
        rcases List.mem_append.mp hm with hm | hm
        · exact available_cons (hws _ hm) _
        · have heq := List.mem_singleton.mp hm
          exact Or.inr (heq.symm ▸ List.mem_cons_self)
      obtain ⟨qs, hbuilt, hlen, hcover⟩ :=
        ih (fun g hg => hf g (List.mem_cons_of_mem _ hg)) (ws ++ [w]) (w :: prog) hb ha
      exact ⟨qs, hbuilt, by simp only [List.length_cons] at hlen ⊢; omega, hcover⟩

theorem circuit_as_signals {n : ℕ} (C : Circuit) (hC : FanInTwo C) :
    ∃ prog : List (Signal n), Built prog ∧ prog.length = C.size ∧
      ∀ o : ℕ, Available prog (fun x => (C.wires (List.ofFn x)).getD o false) := by
  let ws := List.ofFn (readInput : Fin n → Signal n)
  have hws : ∀ f ∈ ws, Available ([] : List (Signal n)) f := by
    intro f hf
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
    exact Or.inl (Or.inr ⟨i, rfl⟩)
  obtain ⟨prog, hb, hsize, hc⟩ := signalWires_build C.gates hC ws [] trivial hws
  refine ⟨prog, hb, by simpa [Circuit.size] using hsize, fun o => ?_⟩
  have heq : (fun x => (C.wires (List.ofFn x)).getD o false) =
      (signalWires C.gates ws).getD o (constant false) := by
    funext x
    have hw : (ws.map fun w => w x) = List.ofFn x := by
      simp only [ws, List.map_ofFn]
      rfl
    rw [← signal_getD_map _ x o, signalWires_evaluated, hw]
    rfl
  rw [heq]
  exact getD_available hc o

def star {n : ℕ} (c : Fin n) (L : Finset (Fin n)) : Signal n :=
  fun x => x c && decide (∃ i ∈ L, x i = true)

def inputMask {n : ℕ} (s : Finset (Fin n)) : Bits n := fun i => decide (i ∈ s)

theorem star_mask_true {n : ℕ} (c : Fin n) (L s : Finset (Fin n)) :
    star c L (inputMask s) = true ↔ c ∈ s ∧ ∃ i ∈ L, i ∈ s := by
  simp [star, inputMask]

theorem star_restrictAt_of_ne {n : ℕ} {i c : Fin n} (L : Finset (Fin n)) (h : c ≠ i) :
    restrictAt i (star c L) = star c (L.erase i) := by
  funext x
  have he : (∃ j ∈ L, (Function.update x i false) j = true) ↔
      ∃ j ∈ L.erase i, x j = true := by
    constructor
    · rintro ⟨j, hj, hjx⟩
      have hji : j ≠ i := by
        intro heq
        subst j
        simp at hjx
      exact ⟨j, Finset.mem_erase.mpr ⟨hji, hj⟩,
        by simpa [Function.update_of_ne hji] using hjx⟩
    · rintro ⟨j, hj, hjx⟩
      obtain ⟨hji, hj⟩ := Finset.mem_erase.mp hj
      exact ⟨j, hj, by simpa [Function.update_of_ne hji] using hjx⟩
  simp [restrictAt, star, Function.update_of_ne h, he]

theorem star_stable_of_notMem {n : ℕ} {i c : Fin n} {L : Finset (Fin n)}
    (hc : c ≠ i) (hL : i ∉ L) : Stable i (star c L) := by
  unfold Stable
  rw [star_restrictAt_of_ne L hc, Finset.erase_eq_of_notMem hL]

theorem star_unstable_at_center {n : ℕ} (c : Fin n) {L : Finset (Fin n)}
    (hL : L.Nonempty) : ¬ Stable c (star c L) := by
  intro hs
  obtain ⟨i, hi⟩ := hL
  have heq := congrFun hs (fun _ => true)
  simp [restrictAt, star] at heq
  exact heq i hi

theorem star_unstable_at_leaf {n : ℕ} {c i : Fin n} {L : Finset (Fin n)}
    (hc : c ∉ L) (hi : i ∈ L) : ¬ Stable i (star c L) := by
  have hci : c ≠ i := by
    intro heq
    exact hc (heq.symm ▸ hi)
  intro hs
  have heq := congrFun ((star_restrictAt_of_ne L hci).symm.trans hs) (inputMask {c,i})
  have htrue : star c L (inputMask {c,i}) = true :=
    (star_mask_true _ _ _).mpr ⟨by simp, i, hi, by simp⟩
  have hfalse : star c (L.erase i) (inputMask {c,i}) ≠ true := by
    intro h
    obtain ⟨_, j, hj, hmem⟩ := (star_mask_true _ _ _).mp h
    have hjL := Finset.mem_erase.mp hj
    rcases Finset.mem_insert.mp hmem with rfl | hj'
    · exact hc hjL.2
    · exact hjL.1 (Finset.mem_singleton.mp hj')
  exact hfalse (heq.trans htrue)

theorem star_not_atom {n : ℕ} {c : Fin n} {L : Finset (Fin n)}
    (hc : c ∉ L) (hL : L.Nonempty) : ¬ Atom (star c L) := by
  have hs := star_unstable_at_center c hL
  obtain ⟨i, hi⟩ := hL
  have ht := star_unstable_at_leaf hc hi
  rintro (⟨b, hb⟩ | ⟨j, hj⟩)
  · apply hs
    rw [hb]
    rfl
  · have hjc : j = c := by
      by_contra hn
      apply hs
      rw [hj]
      exact restrictAt_read_ne hn
    subst j
    apply ht
    rw [hj]
    exact restrictAt_read_ne (by intro heq; exact hc (heq.symm ▸ hi))

theorem distinct_stars {n : ℕ} {c1 c2 : Fin n} {L1 L2 : Finset (Fin n)}
    (hcentres : c1 ≠ c2) (hL1 : L1.Nonempty) (hL2 : L2.Nonempty)
    (hnoEdge : ¬ (c1 ∈ L2 ∧ c2 ∈ L1)) :
    star c1 L1 ≠ star c2 L2 := by
  intro heq
  by_cases hc : c1 ∈ L2
  · have hnot : c2 ∉ L1 := fun hm => hnoEdge ⟨hc, hm⟩
    exact star_unstable_at_center c2 hL2 (heq ▸ star_stable_of_notMem hcentres hnot)
  · exact star_unstable_at_center c1 hL1 (heq.symm ▸
      star_stable_of_notMem hcentres.symm hc)

theorem two_nonatomic_signals_need_two_gates {n : ℕ} {gs : List (Signal n)}
    {f g : Signal n} (hf : Available gs f) (hg : Available gs g)
    (hf' : ¬ Atom f) (hg' : ¬ Atom g) (hne : f ≠ g) :
    2 ≤ gs.length := by
  classical
  have hsub : ({f,g} : Finset (Signal n)) ⊆ gs.toFinset := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact List.mem_toFinset.mpr (hf.resolve_left hf')
    · have heq := Finset.mem_singleton.mp hu
      exact List.mem_toFinset.mpr (heq.symm ▸ hg.resolve_left hg')
  have hcard := (Finset.card_le_card hsub).trans (List.toFinset_card_le gs)
  simpa [Finset.card_pair hne] using hcard

theorem rest_of_star_after_fixing {n : ℕ} {c1 c2 : Fin n} {L1 L2 : Finset (Fin n)}
    (hc1 : c1 ∉ L1) (hc2 : c2 ∉ L2) (p1 p2 : Fin n) (hp1 : p1 ∈ L1) (hp2 : p2 ∈ L2)
    (gs : List (Signal n)) (hgs : Built gs)
    (hfg1 : Available gs (star c1 L1)) (hfg2 : Available gs (star c2 L2))
    (removed : Finset (Fin n))
    (hremoved : ∀ i ∈ removed, i ≠ c1 ∧ i ≠ c2 ∧ i ≠ p1 ∧ i ≠ p2 ∧ i ∈ L1 ∪ L2) :
    ∃ qs : List (Signal n), Built qs ∧ qs.length + removed.card ≤ gs.length ∧
      Available qs (star c1 (L1 \ removed)) ∧ Available qs (star c2 (L2 \ removed)) := by
  induction removed using Finset.induction_on with
  | empty => exact ⟨gs, hgs, by simp, by simpa using hfg1, by simpa using hfg2⟩
  | insert i removed hi ih =>
      have hi' := hremoved i (Finset.mem_insert_self _ _)
      obtain ⟨qs, hbuilt, hlen, hf1, hf2⟩ := ih
        (fun j hj => hremoved j (Finset.mem_insert_of_mem hj))
      have hcL1 : c1 ∉ L1 \ removed := fun hm => hc1 (Finset.mem_sdiff.mp hm).1
      have hcL2 : c2 ∉ L2 \ removed := fun hm => hc2 (Finset.mem_sdiff.mp hm).1
      have hp1' : p1 ∈ L1 \ removed := Finset.mem_sdiff.mpr ⟨hp1, fun hm =>
        (hremoved p1 (Finset.mem_insert_of_mem hm)).2.2.1 rfl⟩
      have hp2' : p2 ∈ L2 \ removed := Finset.mem_sdiff.mpr ⟨hp2, fun hm =>
        (hremoved p2 (Finset.mem_insert_of_mem hm)).2.2.2.1 rfl⟩
      obtain ⟨rs, hbr, _, hcover, hsave⟩ := restrict_built i qs hbuilt
      have hstrict : rs.length < qs.length := by
        rcases hsave with hshort | hstill
        · exact hshort
        · exfalso
          rcases Finset.mem_union.mp hi'.2.2.2.2 with hm | hm
          · have ha := hf1.resolve_left (star_not_atom hcL1 ⟨p1, hp1'⟩)
            exact star_unstable_at_leaf hcL1 (Finset.mem_sdiff.mpr ⟨hm, hi⟩) (hstill _ ha)
          · have ha := hf2.resolve_left (star_not_atom hcL2 ⟨p2, hp2'⟩)
            exact star_unstable_at_leaf hcL2 (Finset.mem_sdiff.mpr ⟨hm, hi⟩) (hstill _ ha)
      have herase (L : Finset (Fin n)) : (L \ removed).erase i = L \ insert i removed := by
        ext j
        simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, not_or]
        tauto
      have hnew1 := restrictAt_available i hcover hf1
      have hnew2 := restrictAt_available i hcover hf2
      rw [star_restrictAt_of_ne _ hi'.1.symm, herase] at hnew1
      rw [star_restrictAt_of_ne _ hi'.2.1.symm, herase] at hnew2
      refine ⟨rs, hbr, ?_, hnew1, hnew2⟩
      rw [Finset.card_insert_of_notMem hi]
      omega

def Observes {n : ℕ} (a b f : Signal n) : Prop :=
  ∀ x y, a x = a y → b x = b y → f x = f y

theorem gateStep_observes {n : ℕ} {gs : List (Signal n)} {f : Signal n}
    (h : GateStep gs f) :
    ∃ a b, Available gs a ∧ Available gs b ∧ Observes a b f := by
  rcases h with ha | ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, rfl | rfl⟩
  · exact ⟨f, constant false, ha, constant_available _ _, fun _ _ h _ => h⟩
  · exact ⟨a, constant false, ha, constant_available _ _, fun _ _ h _ => congrArg Bool.not h⟩
  · exact ⟨a, b, ha, hb, fun _ _ h₁ h₂ => congrArg₂ Bool.and h₁ h₂⟩
  · exact ⟨a, b, ha, hb, fun _ _ h₁ h₂ => congrArg₂ Bool.or h₁ h₂⟩

theorem observes_swap {n : ℕ} {a b f : Signal n} (h : Observes a b f) : Observes b a f :=
  fun x y hb ha => h x y ha hb

theorem stable_of_observes {n : ℕ} {i : Fin n} {a b f : Signal n}
    (h : Observes a b f) (ha : Stable i a) (hb : Stable i b) : Stable i f :=
  funext fun x => h (Function.update x i false) x (congrFun ha x) (congrFun hb x)

theorem atom_has_small_support {n : ℕ} {f : Signal n} (h : Atom f) :
    ∃ support : Finset (Fin n), support.card ≤ 1 ∧ ∀ i ∉ support, Stable i f := by
  rcases h with ⟨b, rfl⟩ | ⟨j, rfl⟩
  · exact ⟨∅, by simp, fun _ _ => rfl⟩
  · refine ⟨{j}, by simp, fun i hi => restrictAt_read_ne ?_⟩
    simpa [eq_comm] using hi

theorem two_atoms_cannot_observe_three_active {n : ℕ} {f a b : Signal n}
    (ha : Atom a) (hb : Atom b) (h : Observes a b f)
    (support : Finset (Fin n)) (hcard : 3 ≤ support.card)
    (hactive : ∀ i ∈ support, ¬ Stable i f) : False := by
  obtain ⟨A, hAsmall, hA⟩ := atom_has_small_support ha
  obtain ⟨B, hBsmall, hB⟩ := atom_has_small_support hb
  have hsub : support ⊆ A ∪ B := by
    intro i hi
    by_contra hn
    have hna : i ∉ A := fun ha => hn (Finset.mem_union.mpr (Or.inl ha))
    have hnb : i ∉ B := fun hb => hn (Finset.mem_union.mpr (Or.inr hb))
    exact hactive i hi (stable_of_observes h (hA i hna) (hB i hnb))
  have hsize := (Finset.card_le_card hsub).trans (Finset.card_union_le A B)
  omega

theorem update_inputMask_pair {n : ℕ} {c i : Fin n} (hci : c ≠ i) :
    Function.update (inputMask {c,i}) i false = inputMask {c} := by
  funext j
  by_cases hj : j = i
  · simp [hj, inputMask, Ne.symm hci]
  · simp [inputMask, hj]

theorem atom_and_first_cannot_observe_second {n : ℕ} {c1 c2 p : Fin n}
    (h12 : c1 ≠ c2) (h1p : c1 ≠ p) (h2p : c2 ≠ p)
    {a : Signal n} (ha : Atom a)
    (ho : Observes (star c1 {p}) a (star c2 {c1,p})) : False := by
  obtain ⟨A, hAsmall, hA⟩ := atom_has_small_support ha
  have hpair : ({c1,p} : Finset (Fin n)).card = 2 := Finset.card_pair h1p
  obtain ⟨i, hi, hiA⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := A) (t := ({c1,p} : Finset (Fin n))) (by omega)
  have hc2i : c2 ≠ i := by
    intro heq
    subst i
    simp [Ne.symm h12, h2p] at hi
  let x := inputMask ({c2,i} : Finset (Fin n))
  let y := Function.update x i false
  have hy : y = inputMask {c2} := update_inputMask_pair hc2i
  have hfx : star c1 {p} x = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    have ht' := (star_mask_true _ _ _).mp ht
    obtain ⟨j, hj, hjmem⟩ := ht'.2
    have hjp := Finset.mem_singleton.mp hj
    have hpi : p = i := by simpa [h2p.symm, hjp] using hjmem
    have hc1i : c1 = i := by simpa [h12] using ht'.1
    exact h1p (hc1i.trans hpi.symm)
  have hfy : star c1 {p} y = false := by
    rw [hy]
    apply Bool.eq_false_iff.mpr
    intro ht
    exact h12 (Finset.mem_singleton.mp ((star_mask_true _ _ _).mp ht).1)
  have hgx : star c2 {c1,p} x = true :=
    (star_mask_true _ _ _).mpr ⟨by simp, i, hi, by simp⟩
  have hgy : star c2 {c1,p} y = false := by
    rw [hy]
    apply Bool.eq_false_iff.mpr
    intro ht
    obtain ⟨_, j, hj, hjmem⟩ := (star_mask_true _ _ _).mp ht
    have hjc := Finset.mem_singleton.mp hjmem
    simp [hjc, h12.symm, h2p] at hj
  have heq := ho x y (hfx.trans hfy.symm) (congrFun (hA i hiA) x).symm
  simp [hgx, hgy] at heq

theorem second_needs_three_inputs {n : ℕ} {c1 c2 p : Fin n}
    (h12 : c1 ≠ c2) (h1p : c1 ≠ p) (h2p : c2 ≠ p)
    {a b : Signal n} (ha : Atom a) (hb : Atom b) (h : Observes a b (star c2 {c1,p})) :
    False := by
  apply two_atoms_cannot_observe_three_active ha hb h ({c2,c1,p} : Finset (Fin n))
  · have hc2 : c2 ∉ ({c1,p} : Finset (Fin n)) := by simp [h12.symm, h2p]
    rw [Finset.card_insert_of_notMem hc2, Finset.card_pair h1p]
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact star_unstable_at_center _ ⟨c1, by simp⟩
    · exact star_unstable_at_leaf (by simp [h12.symm, h2p]) hj

theorem second_cannot_be_first_gate {n : ℕ} {c1 c2 p : Fin n}
    (h12 : c1 ≠ c2) (h1p : c1 ≠ p) (h2p : c2 ≠ p) :
    ¬ GateStep [] (star c2 {c1,p}) := by
  intro h
  obtain ⟨a, b, ha, hb, hab⟩ := gateStep_observes h
  exact second_needs_three_inputs h12 h1p h2p
    (ha.resolve_right (by simp)) (hb.resolve_right (by simp)) hab

theorem second_cannot_follow_first {n : ℕ} {c1 c2 p : Fin n}
    (h12 : c1 ≠ c2) (h1p : c1 ≠ p) (h2p : c2 ≠ p) :
    ¬ GateStep [star c1 {p}] (star c2 {c1,p}) := by
  intro h
  obtain ⟨a, b, ha, hb, hab⟩ := gateStep_observes h
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact second_needs_three_inputs h12 h1p h2p ha hb hab
  · have heq := List.mem_singleton.mp hb
    exact atom_and_first_cannot_observe_second h12 h1p h2p ha (heq ▸ observes_swap hab)
  · have heq := List.mem_singleton.mp ha
    exact atom_and_first_cannot_observe_second h12 h1p h2p hb (heq ▸ hab)
  · have heqa := List.mem_singleton.mp ha
    have heqb := List.mem_singleton.mp hb
    apply atom_and_first_cannot_observe_second h12 h1p h2p (Or.inl ⟨false, rfl⟩)
    intro x y heq _
    exact hab x y (heqa.symm ▸ heq) (heqb.symm ▸ heq)

theorem shared_center_three_gates {n : ℕ} {c1 c2 p : Fin n}
    (h12 : c1 ≠ c2) (h1p : c1 ≠ p) (h2p : c2 ≠ p)
    (gs : List (Signal n)) (hgs : Built gs)
    (hf1 : Available gs (star c1 {p})) (hf2 : Available gs (star c2 {c1,p})) :
    3 ≤ gs.length := by
  have hn1 := star_not_atom (c := c1) (L := {p}) (by simp [h1p]) (by simp)
  have hn2 := star_not_atom (c := c2) (L := {c1,p}) (by simp [h12.symm, h2p]) (by simp)
  have hne := distinct_stars (L1 := {p}) (L2 := {c1,p}) h12 (by simp) (by simp) (by simp [h2p])
  have htwo := two_nonatomic_signals_need_two_gates hf1 hf2 hn1 hn2 hne
  by_contra hn
  rcases gs with _ | ⟨last, _ | ⟨first, _ | ⟨next, rest⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at htwo hn
  · omega
  · omega
  · have hnotFirst : star c2 {c1,p} ≠ first := by
      intro heq
      exact second_cannot_be_first_gate h12 h1p h2p (heq.symm ▸ hgs.1.2)
    have hlast : star c2 {c1,p} = last :=
      (List.mem_cons.mp (hf2.resolve_left hn2)).resolve_right
        (fun h => hnotFirst (List.mem_singleton.mp h))
    have hfirst : star c1 {p} = first :=
      List.mem_singleton.mp ((List.mem_cons.mp (hf1.resolve_left hn1)).resolve_left
        (fun heq => hne (heq.trans hlast.symm)))
    exact second_cannot_follow_first h12 h1p h2p (hfirst.symm ▸ hlast.symm ▸ hgs.2)
  · omega

theorem trim_to_kept_leaves {n : ℕ} {c1 c2 : Fin n} {L1 L2 : Finset (Fin n)}
    (hc1 : c1 ∉ L1) (hc2 : c2 ∉ L2) {p1 p2 : Fin n} (hp1 : p1 ∈ L1) (hp2 : p2 ∈ L2)
    (gs : List (Signal n)) (hgs : Built gs)
    (hfg1 : Available gs (star c1 L1)) (hfg2 : Available gs (star c2 L2))
    (kept : Finset (Fin n)) (hk1 : c1 ∈ kept) (hk2 : c2 ∈ kept)
    (hkp1 : p1 ∈ kept) (hkp2 : p2 ∈ kept) :
    ∃ qs : List (Signal n), Built qs ∧
      qs.length + (L1 ∪ L2).card ≤ gs.length + (L1 ∩ kept ∪ L2 ∩ kept).card ∧
      Available qs (star c1 (L1 ∩ kept)) ∧ Available qs (star c2 (L2 ∩ kept)) := by
  let removed := (L1 ∪ L2) \ kept
  have hno : ∀ i ∈ removed, i ≠ c1 ∧ i ≠ c2 ∧ i ≠ p1 ∧ i ≠ p2 ∧ i ∈ L1 ∪ L2 := by
    intro i hi
    have hm := Finset.mem_sdiff.mp hi
    exact ⟨fun h => hm.2 (h.symm ▸ hk1), fun h => hm.2 (h.symm ▸ hk2),
      fun h => hm.2 (h.symm ▸ hkp1), fun h => hm.2 (h.symm ▸ hkp2), hm.1⟩
  obtain ⟨qs, hbuilt, hlen, hf1, hf2⟩ :=
    rest_of_star_after_fixing hc1 hc2 p1 p2 hp1 hp2 gs hgs hfg1 hfg2 removed hno
  have h₁ : L1 \ removed = L1 ∩ kept := by
    ext i
    simp [removed]
    tauto
  have h₂ : L2 \ removed = L2 ∩ kept := by
    ext i
    simp [removed]
    tauto
  have hrest : L1 ∩ kept ∪ L2 ∩ kept = (L1 ∪ L2) ∩ kept := by
    ext i
    simp
    tauto
  have hsplit : removed.card + (L1 ∩ kept ∪ L2 ∩ kept).card = (L1 ∪ L2).card := by
    rw [hrest]
    exact Finset.card_sdiff_add_card_inter _ _
  rw [h₁] at hf1
  rw [h₂] at hf2
  exact ⟨qs, hbuilt, by omega, hf1, hf2⟩

theorem two_gate_trim {n : ℕ} {c1 c2 : Fin n} {L1 L2 kept : Finset (Fin n)}
    (hcentres : c1 ≠ c2) (hc1 : c1 ∉ L1) (hc2 : c2 ∉ L2)
    (hnoEdge : ¬ (c1 ∈ L2 ∧ c2 ∈ L1))
    (hne1 : (L1 ∩ kept).Nonempty) (hne2 : (L2 ∩ kept).Nonempty)
    {qs : List (Signal n)} (hf1 : Available qs (star c1 (L1 ∩ kept)))
    (hf2 : Available qs (star c2 (L2 ∩ kept))) : 2 ≤ qs.length := by
  have hn1 := star_not_atom (L := L1 ∩ kept) (fun hm => hc1 (Finset.mem_inter.mp hm).1) hne1
  have hn2 := star_not_atom (L := L2 ∩ kept) (fun hm => hc2 (Finset.mem_inter.mp hm).1) hne2
  have hne := distinct_stars hcentres hne1 hne2
    (fun h => hnoEdge ⟨(Finset.mem_inter.mp h.1).1, (Finset.mem_inter.mp h.2).1⟩)
  exact two_nonatomic_signals_need_two_gates hf1 hf2 hn1 hn2 hne

theorem cross_shared_lower {n : ℕ} {c1 c2 p : Fin n} {L1 L2 : Finset (Fin n)}
    (hcentres : c1 ≠ c2) (hc1 : c1 ∉ L1) (hc2 : c2 ∉ L2)
    (hcross : c1 ∈ L2) (hncross : c2 ∉ L1) (hp1 : p ∈ L1) (hp2 : p ∈ L2)
    (gs : List (Signal n)) (hgs : Built gs)
    (hf1 : Available gs (star c1 L1)) (hf2 : Available gs (star c2 L2)) :
    L1.card + L2.card + 1 ≤ gs.length + (L1 ∩ L2).card := by
  let kept : Finset (Fin n) := {c1,c2,p}
  obtain ⟨qs, hqb, hcost, hq1, hq2⟩ := trim_to_kept_leaves hc1 hc2 hp1 hp2 gs hgs hf1 hf2 kept
    (by simp [kept]) (by simp [kept]) (by simp [kept]) (by simp [kept])
  have hK1 : L1 ∩ kept = {p} := by
    ext i
    simp only [kept, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hi, rfl | rfl | rfl⟩
      · exact (hc1 hi).elim
      · exact (hncross hi).elim
      · rfl
    · rintro rfl
      exact ⟨hp1, Or.inr (Or.inr rfl)⟩
  have hK2 : L2 ∩ kept = {c1,p} := by
    ext i
    simp only [kept, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hi, rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact (hc2 hi).elim
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨hcross, Or.inl rfl⟩
      · exact ⟨hp2, Or.inr (Or.inr rfl)⟩
  have hp1ne : c1 ≠ p := fun heq => hc1 (heq.symm ▸ hp1)
  have hp2ne : c2 ≠ p := fun heq => hc2 (heq.symm ▸ hp2)
  rw [hK1] at hq1
  rw [hK2] at hq2
  have hthree := shared_center_three_gates hcentres hp1ne hp2ne qs hqb hq1 hq2
  have hunion : ({p} : Finset (Fin n)) ∪ {c1,p} = {c1,p} := by simp
  rw [hK1, hK2, hunion, Finset.card_pair hp1ne] at hcost
  have hcard := Finset.card_union_add_card_inter L1 L2
  omega

theorem common_without_cross_lower {n : ℕ} {c1 c2 p : Fin n} {L1 L2 : Finset (Fin n)}
    (hcentres : c1 ≠ c2) (hc1 : c1 ∉ L1) (hc2 : c2 ∉ L2)
    (hcross1 : c1 ∉ L2) (hcross2 : c2 ∉ L1) (hp1 : p ∈ L1) (hp2 : p ∈ L2)
    (gs : List (Signal n)) (hgs : Built gs)
    (hf1 : Available gs (star c1 L1)) (hf2 : Available gs (star c2 L2)) :
    L1.card + L2.card + 1 ≤ gs.length + (L1 ∩ L2).card := by
  let kept : Finset (Fin n) := {c1,c2,p}
  obtain ⟨qs, _, hcost, hq1, hq2⟩ := trim_to_kept_leaves hc1 hc2 hp1 hp2 gs hgs hf1 hf2 kept
    (by simp [kept]) (by simp [kept]) (by simp [kept]) (by simp [kept])
  have hpp : p ∈ kept := by simp [kept]
  have htwo := two_gate_trim hcentres hc1 hc2 (fun h => hcross1 h.1)
    ⟨p, Finset.mem_inter.mpr ⟨hp1, hpp⟩⟩ ⟨p, Finset.mem_inter.mpr ⟨hp2, hpp⟩⟩ hq1 hq2
  have hsub : L1 ∩ kept ∪ L2 ∩ kept ⊆ {p} := by
    intro i hi
    have hmem : i ∈ L1 ∪ L2 := by
      rcases Finset.mem_union.mp hi with h | h
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp h).1)
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mp h).1)
    have hkeep : i ∈ kept := by
      rcases Finset.mem_union.mp hi with h | h <;> exact (Finset.mem_inter.mp h).2
    simp only [kept, Finset.mem_insert, Finset.mem_singleton] at hkeep
    rcases hkeep with rfl | rfl | rfl
    · simp [hc1, hcross1] at hmem
    · simp [hc2, hcross2] at hmem
    · simp
  have hsize := Finset.card_le_card hsub
  simp at hsize
  have hcard := Finset.card_union_add_card_inter L1 L2
  omega

theorem disjoint_leaves_lower {n : ℕ} {c1 c2 : Fin n} {L1 L2 : Finset (Fin n)}
    (hcentres : c1 ≠ c2) (hc1 : c1 ∉ L1) (hc2 : c2 ∉ L2)
    (hne1 : L1.Nonempty) (hne2 : L2.Nonempty)
    (hnoEdge : ¬ (c1 ∈ L2 ∧ c2 ∈ L1)) (hdisj : L1 ∩ L2 = ∅)
    (gs : List (Signal n)) (hgs : Built gs)
    (hf1 : Available gs (star c1 L1)) (hf2 : Available gs (star c2 L2)) :
    L1.card + L2.card ≤ gs.length := by
  have choose1 : ∃ p ∈ L1, c2 ∈ L1 → c2 = p := by
    by_cases h : c2 ∈ L1
    · exact ⟨c2, h, fun _ => rfl⟩
    · obtain ⟨p, hp⟩ := hne1
      exact ⟨p, hp, fun hh => (h hh).elim⟩
  have choose2 : ∃ p ∈ L2, c1 ∈ L2 → c1 = p := by
    by_cases h : c1 ∈ L2
    · exact ⟨c1, h, fun _ => rfl⟩
    · obtain ⟨p, hp⟩ := hne2
      exact ⟨p, hp, fun hh => (h hh).elim⟩
  obtain ⟨p1, hp1, hchoose1⟩ := choose1
  obtain ⟨p2, hp2, hchoose2⟩ := choose2
  let kept : Finset (Fin n) := {c1,c2,p1,p2}
  have hkp1 : p1 ∈ kept := by simp [kept]
  have hkp2 : p2 ∈ kept := by simp [kept]
  obtain ⟨qs, _, hcost, hq1, hq2⟩ := trim_to_kept_leaves hc1 hc2 hp1 hp2 gs hgs hf1 hf2 kept
    (by simp [kept]) (by simp [kept]) hkp1 hkp2
  have htwo := two_gate_trim hcentres hc1 hc2 hnoEdge
    ⟨p1, Finset.mem_inter.mpr ⟨hp1, hkp1⟩⟩ ⟨p2, Finset.mem_inter.mpr ⟨hp2, hkp2⟩⟩ hq1 hq2
  have hsub : L1 ∩ kept ∪ L2 ∩ kept ⊆ {p1,p2} := by
    intro i hi
    have hmem : i ∈ L1 ∪ L2 := by
      rcases Finset.mem_union.mp hi with h | h
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp h).1)
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mp h).1)
    have hkeep : i ∈ kept := by
      rcases Finset.mem_union.mp hi with h | h <;> exact (Finset.mem_inter.mp h).2
    simp only [kept, Finset.mem_insert, Finset.mem_singleton] at hkeep
    rcases hkeep with rfl | rfl | rfl | rfl
    · have h : i ∈ L2 := by simpa [hc1] using hmem
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (hchoose2 h)))
    · have h : i ∈ L1 := by simpa [hc2] using hmem
      exact Finset.mem_insert.mpr (Or.inl (hchoose1 h))
    · simp
    · simp
  have hsize := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have hcard := Finset.card_union_add_card_inter L1 L2
  rw [hdisj, Finset.card_empty] at hcard
  simp at hsize
  omega

theorem star_pair_lower_bound {n : ℕ} {c1 c2 : Fin n} {L1 L2 : Finset (Fin n)}
    (hcentres : c1 ≠ c2) (hc1 : c1 ∉ L1) (hc2 : c2 ∉ L2)
    (hne1 : L1.Nonempty) (hne2 : L2.Nonempty) (hnoEdge : ¬ (c1 ∈ L2 ∧ c2 ∈ L1))
    (gs : List (Signal n)) (hgs : Built gs)
    (hf1 : Available gs (star c1 L1)) (hf2 : Available gs (star c2 L2)) :
    L1.card + L2.card + 1 ≤ gs.length + max (L1 ∩ L2).card 1 := by
  by_cases hempty : L1 ∩ L2 = ∅
  · have hb := disjoint_leaves_lower hcentres hc1 hc2 hne1 hne2 hnoEdge hempty gs hgs hf1 hf2
    simpa [hempty] using Nat.add_le_add_right hb 1
  · obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    have hpos : 1 ≤ (L1 ∩ L2).card := Finset.card_pos.mpr ⟨p, hp⟩
    rw [max_eq_left hpos]
    obtain ⟨hp1, hp2⟩ := Finset.mem_inter.mp hp
    by_cases hcross1 : c1 ∈ L2
    · exact cross_shared_lower hcentres hc1 hc2 hcross1
        (fun h => hnoEdge ⟨hcross1, h⟩) hp1 hp2 gs hgs hf1 hf2
    · by_cases hcross2 : c2 ∈ L1
      · simpa [Nat.add_comm L2.card L1.card, Finset.inter_comm L2 L1] using
          cross_shared_lower hcentres.symm hc2 hc1 hcross2 hcross1 hp2 hp1 gs hgs hf2 hf1
      · exact common_without_cross_lower hcentres hc1 hc2 hcross1 hcross2 hp1 hp2 gs hgs hf1 hf2

def GoodGate (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

def runGates (gs : List Gate) (ws : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) ws

theorem runGates_append (g h : List Gate) (ws : List Bool) :
    runGates (g ++ h) ws = runGates h (runGates g ws) := by
  simp [runGates, List.foldl_append]

theorem runGates_length (g : List Gate) (ws : List Bool) :
    (runGates g ws).length = ws.length + g.length := by
  induction g generalizing ws with
  | nil => simp [runGates]
  | cons g gs ih =>
      change (runGates gs (ws ++ [_])).length = _
      rw [ih]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega

theorem runGates_getD_prefix (g : List Gate) (ws : List Bool) {i : ℕ} (hi : i < ws.length) :
    (runGates g ws).getD i false = ws.getD i false := by
  induction g generalizing ws with
  | nil => rfl
  | cons g gs ih =>
      change (runGates gs (ws ++ [_])).getD i false = _
      rw [ih (ws ++ [_]) (by simp; omega), List.getD_append _ _ _ _ hi]

theorem getD_snoc_new (ws : List Bool) (b : Bool) :
    (ws ++ [b]).getD ws.length false = b := by
  rw [List.getD_append_right _ _ _ _ le_rfl]
  simp

theorem any_agree {α : Type} (is : List α) (p q : α → Bool)
    (h : ∀ i ∈ is, p i = q i) : is.any p = is.any q := by
  induction is with
  | nil => rfl
  | cons i is ih =>
      simp only [List.any_cons]
      rw [h i List.mem_cons_self, ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]

def orFrom (next a : ℕ) (inds : List ℕ) : List Gate × ℕ :=
  match inds with
  | [] => ([], a)
  | i :: is =>
      let tail := orFrom (next + 1) next is
      (⟨GateOp.or, [a,i]⟩ :: tail.1, tail.2)

theorem orFrom_shape (next a : ℕ) (is : List ℕ) :
    (orFrom next a is).1.length = is.length ∧ ∀ g ∈ (orFrom next a is).1, GoodGate g := by
  induction is generalizing next a with
  | nil => simp [orFrom]
  | cons i is ih =>
      obtain ⟨hl, hg⟩ := ih (next + 1) next
      constructor
      · simp [orFrom, hl]
      · intro g hm
        rcases List.mem_cons.mp hm with rfl | hm
        · simp [GoodGate]
        · exact hg _ hm

theorem orFrom_run (ws : List Bool) (a : ℕ) (is : List ℕ)
    (ha : a < ws.length) (hinputs : ∀ i ∈ is, i < ws.length) :
    let p := orFrom ws.length a is
    p.2 < ws.length + p.1.length ∧
      (runGates p.1 ws).getD p.2 false =
        (ws.getD a false || is.any (fun i => ws.getD i false)) := by
  induction is generalizing ws a with
  | nil => simpa [orFrom, runGates] using ha
  | cons i is ih =>
      let ws' := ws ++ [ws.getD a false || ws.getD i false]
      have hlen : ws'.length = ws.length + 1 := by simp [ws']
      have hinput' : ∀ j ∈ is, j < ws'.length := by
        intro j hj
        have hji := hinputs j (List.mem_cons_of_mem _ hj)
        omega
      obtain ⟨hb, hv⟩ := ih ws' ws.length (by omega) hinput'
      rw [hlen] at hb hv
      have hval : ws'.getD ws.length false = (ws.getD a false || ws.getD i false) :=
        getD_snoc_new _ _
      have hread : is.any (fun j => ws'.getD j false) =
          is.any (fun j => ws.getD j false) := by
        apply any_agree
        intro j hj
        exact List.getD_append _ _ _ _ (hinputs j (List.mem_cons_of_mem _ hj))
      constructor
      · simp only [orFrom, List.length_cons] at ⊢
        omega
      · have hstep : runGates [⟨GateOp.or, [a,i]⟩] ws = ws' := by
          simp [runGates, GateOp.eval, ws']
        change (runGates ([⟨GateOp.or, [a,i]⟩] ++ (orFrom (ws.length + 1) ws.length is).1) ws).getD
            (orFrom (ws.length + 1) ws.length is).2 false =
          (ws.getD a false || ((i :: is).any fun j => ws.getD j false))
        rw [runGates_append, hstep, hv, hval, hread, List.any_cons, Bool.or_assoc]

def buildOr (next : ℕ) (inputs : List ℕ) : List Gate × ℕ :=
  match inputs with
  | [] => ([], next)
  | a :: is => orFrom next a is

theorem buildOr_shape (next : ℕ) (xs : List ℕ) :
    (buildOr next xs).1.length = xs.length - 1 ∧ ∀ g ∈ (buildOr next xs).1, GoodGate g := by
  cases xs with
  | nil => simp [buildOr]
  | cons a xs => simpa [buildOr] using orFrom_shape next a xs

theorem buildOr_run (ws : List Bool) (xs : List ℕ) (hne : xs ≠ [])
    (hin : ∀ i ∈ xs, i < ws.length) :
    let p := buildOr ws.length xs
    p.2 < (runGates p.1 ws).length ∧
      (runGates p.1 ws).getD p.2 false = xs.any (fun i => ws.getD i false) := by
  cases xs with
  | nil => exact (hne rfl).elim
  | cons a xs =>
      simpa only [buildOr, runGates_length, List.any_cons] using
        orFrom_run ws a xs (hin a List.mem_cons_self) (fun i hi => hin i (List.mem_cons_of_mem _ hi))

def appendStar (next c : ℕ) (inputs : List ℕ) : List Gate × ℕ :=
  let orPlan := buildOr next inputs
  (orPlan.1 ++ [⟨GateOp.and, [c,orPlan.2]⟩], next + orPlan.1.length)

theorem appendStar_shape (next c : ℕ) (xs : List ℕ) (hne : xs ≠ []) :
    (appendStar next c xs).1.length = xs.length ∧
      ∀ g ∈ (appendStar next c xs).1, GoodGate g := by
  obtain ⟨hl, hg⟩ := buildOr_shape next xs
  have hp : 0 < xs.length := by cases xs <;> simp_all
  constructor
  · simp only [appendStar, List.length_append, List.length_cons, List.length_nil, hl]
    omega
  · intro g hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hg _ hm
    · rw [List.mem_singleton.mp hm]
      simp [GoodGate]

theorem appendStar_run (ws : List Bool) (c : ℕ) (xs : List ℕ) (hc : c < ws.length)
    (hne : xs ≠ []) (hin : ∀ i ∈ xs, i < ws.length) :
    let p := appendStar ws.length c xs
    p.2 < (runGates p.1 ws).length ∧
      (runGates p.1 ws).getD p.2 false =
        (ws.getD c false && xs.any (fun i => ws.getD i false)) := by
  let op := buildOr ws.length xs
  obtain ⟨hout, heval⟩ := buildOr_run ws xs hne hin
  have hlen := runGates_length op.1 ws
  constructor
  · simp [appendStar, runGates_length]
  · change (runGates (op.1 ++ [⟨GateOp.and, [c,op.2]⟩]) ws).getD
      (ws.length + op.1.length) false = _
    rw [runGates_append, ← hlen]
    have hstep (w : List Bool) :
        runGates [⟨GateOp.and, [c,op.2]⟩] w =
          w ++ [w.getD c false && w.getD op.2 false] := by
      simp [runGates, GateOp.eval]
    rw [hstep, getD_snoc_new, runGates_getD_prefix _ _ hc, heval]

noncomputable def inputIndices {n : ℕ} (L : Finset (Fin n)) : List ℕ := L.toList.map Fin.val

theorem inputIndices_length {n : ℕ} (L : Finset (Fin n)) :
    (inputIndices L).length = L.card := by simp [inputIndices]

theorem inputIndices_lt {n : ℕ} (L : Finset (Fin n)) (i : ℕ) (hi : i ∈ inputIndices L) :
    i < n := by
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
  exact j.isLt

def leavesTrue {n : ℕ} (L : Finset (Fin n)) (x : Bits n) : Bool :=
  decide (∃ i ∈ L, x i = true)

theorem inputIndices_any {n : ℕ} (L : Finset (Fin n)) (x : Bits n) (ws : List Bool)
    (hw : ∀ i : Fin n, ws.getD i.val false = x i) :
    (inputIndices L).any (fun i => ws.getD i false) = leavesTrue L x := by
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true, show leavesTrue L x = true ↔ ∃ i ∈ L, x i = true from decide_eq_true_iff]
  constructor
  · rintro ⟨i, hi, hx⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    exact ⟨j, Finset.mem_toList.mp hj, (hw j).symm.trans hx⟩
  · rintro ⟨j, hj, hx⟩
    exact ⟨j.val, List.mem_map.mpr ⟨j, Finset.mem_toList.mpr hj, rfl⟩, (hw j).trans hx⟩

theorem leavesTrue_split {n : ℕ} {shared L : Finset (Fin n)} (hsub : shared ⊆ L) (x : Bits n) :
    (leavesTrue shared x || leavesTrue (L \ shared) x) = leavesTrue L x := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, leavesTrue, decide_eq_true_eq]
  constructor
  · rintro (⟨j, hj, hx⟩ | ⟨j, hj, hx⟩)
    · exact ⟨j, hsub hj, hx⟩
    · exact ⟨j, (Finset.mem_sdiff.mp hj).1, hx⟩
  · rintro ⟨j, hj, hx⟩
    by_cases h : j ∈ shared
    · exact Or.inl ⟨j, h, hx⟩
    · exact Or.inr ⟨j, Finset.mem_sdiff.mpr ⟨hj, h⟩, hx⟩

noncomputable def leavesInputs {n : ℕ} (shared L : Finset (Fin n)) (commonOut : ℕ) : List ℕ :=
  (if shared.Nonempty then [commonOut] else []) ++ inputIndices (L \ shared)

theorem leavesInputs_nonempty {n : ℕ} (shared L : Finset (Fin n)) (commonOut : ℕ)
    (hL : L.Nonempty) : leavesInputs shared L commonOut ≠ [] := by
  by_cases hs : shared.Nonempty
  · simp [leavesInputs, hs]
  · have he : shared = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    have hlen : (leavesInputs shared L commonOut).length = L.card := by
      simp [leavesInputs, he, inputIndices_length]
    have hp := Finset.card_pos.mpr hL
    intro heq
    rw [heq, List.length_nil] at hlen
    omega

theorem leavesInputs_valid {n : ℕ} (shared L : Finset (Fin n)) (commonOut width : ℕ)
    (hn : n ≤ width) (hc : shared.Nonempty → commonOut < width) :
    ∀ i ∈ leavesInputs shared L commonOut, i < width := by
  intro i hi
  rcases List.mem_append.mp hi with hi | hi
  · by_cases hs : shared.Nonempty
    · have heq : i = commonOut := by simpa [hs] using hi
      simpa [heq] using hc hs
    · simp [hs] at hi
  · exact (inputIndices_lt _ _ hi).trans_le hn

theorem leavesInputs_eval {n : ℕ} {shared L : Finset (Fin n)} (hsub : shared ⊆ L)
    (x : Bits n) (ws : List Bool) (commonOut : ℕ)
    (hw : ∀ i : Fin n, ws.getD i.val false = x i)
    (hc : shared.Nonempty → ws.getD commonOut false = leavesTrue shared x) :
    (leavesInputs shared L commonOut).any (fun i => ws.getD i false) = leavesTrue L x := by
  unfold leavesInputs
  rw [List.any_append, inputIndices_any _ _ _ hw, ← leavesTrue_split hsub x]
  by_cases hs : shared.Nonempty
  · simp only [hs, ite_true, List.any_cons, List.any_nil, Bool.or_false]
    rw [hc hs]
  · have he : shared = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    simp [he, leavesTrue]

theorem initial_getD {n : ℕ} (x : Bits n) (i : Fin n) :
    (List.ofFn x).getD i.val false = x i := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

theorem star_pair_upper_bound {n : ℕ} (c1 c2 : Fin n) (L1 L2 : Finset (Fin n))
    (hL1 : L1.Nonempty) (hL2 : L2.Nonempty) :
    ∃ C : Circuit, FanInTwo C ∧ C.size + max (L1 ∩ L2).card 1 = L1.card + L2.card + 1 ∧
      ∃ o1 o2 : ℕ, ∀ x : Bits n, (C.wires (List.ofFn x)).getD o1 false = star c1 L1 x ∧
        (C.wires (List.ofFn x)).getD o2 false = star c2 L2 x := by
  let shared := L1 ∩ L2
  let common := buildOr n (inputIndices shared)
  let inputs1 := leavesInputs shared L1 common.2
  let inputs2 := leavesInputs shared L2 common.2
  let start1 := n + common.1.length
  let plan1 := appendStar start1 c1.val inputs1
  let start2 := start1 + plan1.1.length
  let plan2 := appendStar start2 c2.val inputs2
  let C : Circuit := ⟨(common.1 ++ plan1.1) ++ plan2.1, plan2.2⟩
  have hsub1 : shared ⊆ L1 := Finset.inter_subset_left
  have hsub2 : shared ⊆ L2 := Finset.inter_subset_right
  have hne1 := leavesInputs_nonempty shared L1 common.2 hL1
  have hne2 := leavesInputs_nonempty shared L2 common.2 hL2
  obtain ⟨hcommonLength, hcommonGood⟩ := buildOr_shape n (inputIndices shared)
  obtain ⟨hlen1, hgood1⟩ := appendStar_shape start1 c1.val inputs1 hne1
  obtain ⟨hlen2, hgood2⟩ := appendStar_shape start2 c2.val inputs2 hne2
  refine ⟨C, ?_, ?_, plan1.2, plan2.2, ?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · rcases List.mem_append.mp hg with hg | hg
      · exact hcommonGood g hg
      · exact hgood1 g hg
    · exact hgood2 g hg
  · change ((common.1 ++ plan1.1) ++ plan2.1).length + max shared.card 1 =
      L1.card + L2.card + 1
    have hlen0 : common.1.length = shared.card - 1 :=
      hcommonLength.trans (congrArg (fun k : ℕ => k - 1) (inputIndices_length shared))
    have hplan1 : plan1.1.length = inputs1.length := hlen1
    have hplan2 : plan2.1.length = inputs2.length := hlen2
    rw [List.length_append, List.length_append, hlen0, hplan1, hplan2]
    by_cases hs : shared.Nonempty
    · have hp := Finset.card_pos.mpr hs
      have h₁ : inputs1.length = (L1 \ shared).card + 1 := by
        simp [inputs1, leavesInputs, hs, inputIndices_length]
      have h₂ : inputs2.length = (L2 \ shared).card + 1 := by
        simp [inputs2, leavesInputs, hs, inputIndices_length]
      have hcard1 := Finset.card_sdiff_add_card_eq_card hsub1
      have hcard2 := Finset.card_sdiff_add_card_eq_card hsub2
      rw [h₁, h₂, max_eq_left hp]
      omega
    · have he : shared = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      simp [inputs1, inputs2, leavesInputs, he, inputIndices_length, Nat.add_assoc]
  · intro x
    let ws := runGates common.1 (List.ofFn x)
    let ws1 := runGates plan1.1 ws
    have hlenS : ws.length = start1 := by simp [ws, runGates_length, start1]
    have hlenA : ws1.length = start2 := by simp [ws1, runGates_length, hlenS, start2]
    have hnS : n ≤ ws.length := by simp [hlenS, start1]
    have hnA : n ≤ ws1.length := by
      rw [hlenA]
      dsimp [start2, start1]
      omega
    have hreadS (i : Fin n) : ws.getD i.val false = x i := by
      rw [runGates_getD_prefix _ _ (by simp)]
      exact initial_getD x i
    have hreadA (i : Fin n) : ws1.getD i.val false = x i := by
      rw [runGates_getD_prefix _ _ (i.isLt.trans_le hnS), hreadS]
    have hcommon : shared.Nonempty → common.2 < ws.length ∧
        ws.getD common.2 false = leavesTrue shared x := by
      intro hs
      have hne : inputIndices shared ≠ [] := by
        have hlen := inputIndices_length shared
        have hp := Finset.card_pos.mpr hs
        intro heq
        rw [heq] at hlen
        simp at hlen
        omega
      obtain ⟨hb, he⟩ := buildOr_run (List.ofFn x) (inputIndices shared) hne
        (fun i hi => by simpa using inputIndices_lt shared i hi)
      simp only [List.length_ofFn] at hb he
      exact ⟨hb, he.trans (inputIndices_any shared x (List.ofFn x) (initial_getD x))⟩
    have hi1 := leavesInputs_valid shared L1 common.2 ws.length hnS (fun hs => (hcommon hs).1)
    have hi2 := leavesInputs_valid shared L2 common.2 ws1.length hnA (fun hs => by
      have h := (hcommon hs).1
      change common.2 < (runGates plan1.1 ws).length
      rw [runGates_length]
      omega)
    have he1 := leavesInputs_eval hsub1 x ws common.2 hreadS (fun hs => (hcommon hs).2)
    have he2 := leavesInputs_eval hsub2 x ws1 common.2 hreadA (fun hs => by
      rw [runGates_getD_prefix _ _ (hcommon hs).1]
      exact (hcommon hs).2)
    obtain ⟨hbound1, hresult1⟩ := appendStar_run ws c1.val inputs1
      (c1.isLt.trans_le hnS) hne1 hi1
    obtain ⟨_, hresult2⟩ := appendStar_run ws1 c2.val inputs2
      (c2.isLt.trans_le hnA) hne2 hi2
    rw [hlenS] at hbound1 hresult1
    rw [hlenA] at hresult2
    have hwires : C.wires (List.ofFn x) = runGates plan2.1 ws1 := by
      change runGates ((common.1 ++ plan1.1) ++ plan2.1) (List.ofFn x) = _
      rw [runGates_append, runGates_append]
    rw [hwires, runGates_getD_prefix _ _ hbound1]
    exact ⟨by rwa [hreadS, he1] at hresult1, by rwa [hreadA, he2] at hresult2⟩

end PEqualNP.Outside.L_meta_625_aux

theorem PEqualNP.Outside.L_meta_625 :
  ∀ (n s : ℕ) (c1 c2 : Fin n) (L1 L2 : Finset (Fin n)), c1 ≠ c2 → c1 ∉ L1 → c2 ∉ L2 → L1.Nonempty → L2.Nonempty → ¬ (c1 ∈ L2 ∧ c2 ∈ L1) → ((∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ s ∧ ∃ o1 o2 : ℕ, ∀ x : Fin n → Bool, (C.wires (List.ofFn x)).getD o1 false = (x c1 && decide (∃ i ∈ L1, x i = true)) ∧ (C.wires (List.ofFn x)).getD o2 false = (x c2 && decide (∃ i ∈ L2, x i = true))) ↔ L1.card + L2.card + 1 ≤ s + max (L1 ∩ L2).card 1)
  := by
  intro n s c1 c2 L1 L2 hcentres hc1 hc2 hne1 hne2 hnoEdge
  constructor
  · rintro ⟨C, hfan, hsize, o1, o2, hout⟩
    obtain ⟨gs, hgs, hglen, hall⟩ := PEqualNP.Outside.L_meta_625_aux.circuit_as_signals (n := n) C hfan
    have hg1 : (fun x => (C.wires (List.ofFn x)).getD o1 false) =
        PEqualNP.Outside.L_meta_625_aux.star c1 L1 := funext (fun x => (hout x).1)
    have hg2 : (fun x => (C.wires (List.ofFn x)).getD o2 false) =
        PEqualNP.Outside.L_meta_625_aux.star c2 L2 := funext (fun x => (hout x).2)
    have hlow := PEqualNP.Outside.L_meta_625_aux.star_pair_lower_bound hcentres hc1 hc2 hne1 hne2
      hnoEdge gs hgs (hg1 ▸ hall o1) (hg2 ▸ hall o2)
    omega
  · intro hs
    obtain ⟨C, hfan, hsize, o1, o2, hout⟩ :=
      PEqualNP.Outside.L_meta_625_aux.star_pair_upper_bound c1 c2 L1 L2 hne1 hne2
    exact ⟨C, hfan, by omega, o1, o2, hout⟩
