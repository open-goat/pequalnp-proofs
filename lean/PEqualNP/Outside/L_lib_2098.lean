import PEqualNP.Defs


namespace PEqualNP.Outside.L_lib_2098_aux

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity.NestedCover (ReadsBack gateAt)
open PEqualNP.MetaComplexity (FanInTwo)

/-- Evaluate a list of gates, retaining the inputs and the value of every gate. -/
def evaluateGates (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

/-- Replace a requested gate wire by the wires it reads, starting with the last gate. -/
def expandWire (w : ℕ) (g : Gate) (need : Finset ℕ) : Finset ℕ :=
  if w ∈ need then need.erase w ∪ g.inputs.toFinset else need

/-- Compute the input wires needed for the requested outputs from a reversed gate list. -/
def inputWires (base : ℕ) : List Gate → Finset ℕ → Finset ℕ
  | [], need => need
  | g :: gs, need => inputWires base gs (expandWire (base + gs.length) g need)

/-- Whether the wire lists agree at a finite set of indices. -/
def agreeAt (need : Finset ℕ) (x y : List Bool) : Prop :=
  ∀ i ∈ need, x.getD i false = y.getD i false

/-- Each processed binary gate increases the requested set by at most one wire. -/
theorem expandWire_card (w : ℕ) (g : Gate) (need : Finset ℕ) (binary : g.inputs.length ≤ 2) :
    (expandWire w g need).card ≤ need.card + 1 := by
  by_cases hw : w ∈ need
  · simp only [expandWire, ite_eq_left hw]
    have h := Finset.card_union_le (need.erase w) g.inputs.toFinset
    rw [Finset.card_erase_of_mem hw] at h
    have hc := List.toFinset_card_le g.inputs
    have hn : 0 < need.card := Finset.card_pos.mpr ⟨w, hw⟩
    omega
  · simp [expandWire, hw]

/-- At most one new wire per gate can be needed to evaluate all requested outputs. -/
theorem inputWires_card (base : ℕ) (rs : List Gate) (need : Finset ℕ)
    (binary : ∀ g ∈ rs, g.inputs.length ≤ 2) :
    (inputWires base rs need).card ≤ need.card + rs.length := by
  induction rs generalizing need with
  | nil => simp [inputWires]
  | cons g gs ih =>
      have h := ih (expandWire (base + gs.length) g need)
        (fun k hk => binary k (List.mem_cons_of_mem _ hk))
      have h' := expandWire_card (base + gs.length) g need (binary g (by simp))
      simp only [inputWires, List.length_cons]
      omega

/-- The gate computation extends the wire list by exactly one value per gate. -/
theorem evaluateGates_length (rs : List Gate) (x : List Bool) :
    (evaluateGates rs x).length = x.length + rs.length := by
  induction rs generalizing x with
  | nil => simp [evaluateGates]
  | cons g gs ih =>
      simp only [evaluateGates, List.foldl_cons, List.length_cons]
      rw [show gs.foldl
        (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)]) =
        evaluateGates gs (x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)]) from rfl, ih]
      simp
      omega

/-- Agreement after sweeping one gate implies agreement on the formerly requested wires. -/
theorem agreeAt_expandWire {g : Gate} {need : Finset ℕ} {x y : List Bool}
    (lengths : x.length = y.length) (bounded : ∀ i ∈ need, i < x.length + 1)
    (agree : agreeAt (expandWire x.length g need) x y) :
    agreeAt need
      (x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)])
      (y ++ [g.op.eval (g.inputs.map fun i => y.getD i false)]) := by
  intro i hi
  by_cases requested : x.length ∈ need
  · by_cases hiw : i = x.length
    · have values : g.inputs.map (fun j => x.getD j false) =
          g.inputs.map (fun j => y.getD j false) := by
        apply List.map_congr_left
        intro j hj
        apply agree
        simp [expandWire, requested, hj]
      subst i
      rw [values, List.getD_append_right _ _ _ _ (by omega),
        List.getD_append_right _ _ _ _ (by omega)]
      simp [lengths]
    · have hlt : i < x.length := by have := bounded i hi; omega
      rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ (lengths ▸ hlt)]
      exact agree i (by simp [expandWire, requested, hiw, hi])
  · have hlt : i < x.length := by
      have := bounded i hi
      by_contra! h
      exact requested ((show i = x.length by omega) ▸ hi)
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ (lengths ▸ hlt)]
    exact agree i (by simp [expandWire, requested, hi])

/-- Agreement on the live inputs suffices to agree on all requested wire values. -/
theorem agreeAt_inputWires {base : ℕ} (rs : List Gate) (need : Finset ℕ)
    {x y : List Bool} (hx : x.length = base) (hy : y.length = base)
    (back : ReadsBack base ⟨rs.reverse, 0⟩)
    (bounded : ∀ i ∈ need, i < base + rs.length)
    (agree : agreeAt (inputWires base rs need) x y) :
    agreeAt need (evaluateGates rs.reverse x) (evaluateGates rs.reverse y) := by
  induction rs generalizing need with
  | nil => simpa [evaluateGates, inputWires] using agree
  | cons g gs ih =>
      let w := base + gs.length
      have last_back : ∀ i ∈ g.inputs, i < w := by
        intro i hi
        have h := back gs.length (by simp) i
        simpa [gateAt, List.reverse_cons, List.getD_append_right, w] using h (by
          simpa [gateAt, List.reverse_cons, List.getD_append_right] using hi)
      have initial_back : ReadsBack base ⟨gs.reverse, 0⟩ := by
        intro j hj i hi
        simp only [List.length_reverse] at hj
        apply back j (by simp; omega) i
        change i ∈ (((g :: gs).reverse).getD j _).inputs
        rw [List.reverse_cons,
          List.getD_append _ _ _ _ (show j < gs.reverse.length by simpa using hj)]
        exact hi
      have new_bound : ∀ i ∈ expandWire w g need, i < base + gs.length := by
        intro i hi
        by_cases requested : w ∈ need
        · simp only [expandWire, ite_eq_left requested, Finset.mem_union, Finset.mem_erase,
            List.mem_toFinset] at hi
          rcases hi with ⟨ne, old⟩ | operand
          · have := bounded i old
            simp only [List.length_cons] at this
            dsimp [w] at ne
            omega
          · exact last_back i operand
        · simp only [expandWire, ite_eq_right requested] at hi
          have := bounded i hi
          have ne : i ≠ w := fun eq => requested (eq ▸ hi)
          simp only [List.length_cons] at this
          dsimp [w] at ne
          omega
      have prior := ih (expandWire w g need) initial_back new_bound agree
      have xlength : (evaluateGates gs.reverse x).length = w := by
        simp [evaluateGates_length, hx, w]
      have ylength : (evaluateGates gs.reverse y).length = w := by
        simp [evaluateGates_length, hy, w]
      simp only [List.reverse_cons, evaluateGates, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
      apply agreeAt_expandWire (xlength.trans ylength.symm)
      · intro i hi
        rw [xlength]
        exact bounded i hi
      · simpa only [xlength] using prior

/-- The addresses that can affect a function value when the corresponding bit is flipped. -/
noncomputable def essential {n : ℕ} {R : Type*}
    (F : (Fin n → Bool) → R) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => ∃ x, F x ≠ F (Function.update x i (!(x i))))

/-- Every essential address of a pair of outputs is one of their live input wires. -/
theorem essential_live {n : ℕ} {F : (Fin n → Bool) → Bool × Bool} {C : Circuit}
    (back : ReadsBack (n + 2) C) {p q : ℕ}
    (hp : p < n + 2 + C.size) (hq : q < n + 2 + C.size)
    (value : ∀ x : Fin n → Bool,
      let w := C.wires (List.ofFn x ++ [false, true])
      (w.getD p false, w.getD q false) = F x) :
    (essential F).image Fin.val ⊆ inputWires (n + 2) C.gates.reverse {p, q} := by
  classical
  intro i hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨x, changes⟩ : ∃ x, F x ≠ F (Function.update x j (!(x j))) := by
    simpa [essential] using hj
  by_contra absent
  let x' := Function.update x j (!(x j))
  have inputs_agree : agreeAt (inputWires (n + 2) C.gates.reverse {p, q})
      (List.ofFn x ++ [false, true]) (List.ofFn x' ++ [false, true]) := by
    intro w hw
    by_cases hw0 : w < n
    · have hnot : (⟨w, hw0⟩ : Fin n) ≠ j := by
        intro eq
        exact absent ((congrArg Fin.val eq) ▸ hw)
      rw [List.getD_append _ _ _ _ (show w < (List.ofFn x).length by simpa using hw0),
        List.getD_append _ _ _ _ (show w < (List.ofFn x').length by simpa using hw0)]
      simp [List.getD_eq_getElem?_getD, hw0, x', Function.update_of_ne hnot]
    · have hge : n ≤ w := by omega
      rw [List.getD_append_right _ _ _ _ (by simpa using hge),
        List.getD_append_right _ _ _ _ (by simpa using hge)]
      simp
  have outputs_agree := agreeAt_inputWires C.gates.reverse ({p, q} : Finset ℕ)
    (x := List.ofFn x ++ [false, true]) (y := List.ofFn x' ++ [false, true])
    (by simp) (by simp) (by simpa [ReadsBack, gateAt] using back)
    (by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      simp only [List.length_reverse]
      rcases hw with rfl | rfl
      · exact hp
      · exact hq) inputs_agree
  apply changes
  rw [← value x, ← value x']
  apply Prod.ext
  · simpa [List.reverse_reverse, evaluateGates, Circuit.wires] using outputs_agree p (by simp)
  · simpa [List.reverse_reverse, evaluateGates, Circuit.wires] using outputs_agree q (by simp)

/-- A circuit with two designated outputs has at most its gate count plus two
essential addresses, even if it reads constant inputs or contains dead gates. -/
theorem essential_card_le_size {n : ℕ} {F : (Fin n → Bool) → Bool × Bool} {C : Circuit}
    (fan : FanInTwo C) (back : ReadsBack (n + 2) C) {p q : ℕ}
    (hp : p < n + 2 + C.size) (hq : q < n + 2 + C.size)
    (value : ∀ x : Fin n → Bool,
      let w := C.wires (List.ofFn x ++ [false, true])
      (w.getD p false, w.getD q false) = F x) :
    (essential F).card ≤ C.size + 2 := by
  classical
  calc
    (essential F).card = ((essential F).image Fin.val).card :=
      (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ ≤ (inputWires (n + 2) C.gates.reverse {p, q}).card :=
      Finset.card_le_card (essential_live back hp hq value)
    _ ≤ ({p, q} : Finset ℕ).card + C.gates.reverse.length :=
      inputWires_card (n + 2) C.gates.reverse {p, q}
        (fun g hg => (fan g (List.mem_reverse.mp hg)).2)
    _ ≤ C.size + 2 := by
      have h : ({p, q} : Finset ℕ).card ≤ 2 := by
        simpa using (Finset.card_insert_le (s := ({q} : Finset ℕ)) p)
      simp only [Circuit.size, List.length_reverse]
      omega

end PEqualNP.Outside.L_lib_2098_aux


namespace PEqualNP.Outside.L_lib_2098_aux

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity.NestedCover (ReadsBack gateAt)
open PEqualNP.MetaComplexity (FanInTwo)

/-- Apply a map to the inputs and shift all gate wires to the new input offset. -/
def wireRelabel {n m : ℕ} (address : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (address ⟨w, h⟩).val else m + (w - n)

/-- Keep the gates in the same order while changing their input and gate-wire addresses. -/
def relabelCircuit {n m : ℕ} (address : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (fun g => ⟨g.op, g.inputs.map (wireRelabel address)⟩),
    wireRelabel address C.output⟩

/-- Renaming input and gate wires does not increase fan-in or change any gate operation. -/
theorem relabel_fanin {n m : ℕ} (address : Fin n → Fin m) {C : Circuit}
    (fan : FanInTwo C) : FanInTwo (relabelCircuit address C) := by
  intro g hg
  obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hg
  exact ⟨(fan h hh).1, by simpa using (fan h hh).2⟩

/-- Relabeling preserves the order constraint on gate inputs. -/
theorem relabel_readsBack {n m : ℕ} (address : Fin n → Fin m) {C : Circuit}
    (back : ReadsBack n C) : ReadsBack m (relabelCircuit address C) := by
  intro j hj i hi
  have hj' : j < C.gates.length := by simpa [relabelCircuit] using hj
  have gate_eq : gateAt (relabelCircuit address C) j =
      ⟨(gateAt C j).op, (gateAt C j).inputs.map (wireRelabel address)⟩ := by
    simp [gateAt, relabelCircuit, List.getD_eq_getElem?_getD, hj']
  rw [gate_eq] at hi
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hi
  have old := back j hj' u hu
  by_cases hn : u < n
  · have hm := (address ⟨u, hn⟩).isLt
    simp [wireRelabel, hn]
    omega
  · simp [wireRelabel, hn]
    omega

/-- A valid wire remains in range after relabeling, including outputs that are inputs. -/
theorem relabel_wire_lt {n m : ℕ} (address : Fin n → Fin m) {w k : ℕ}
    (hw : w < n + k) : wireRelabel address w < m + k := by
  by_cases hn : w < n
  · have hm := (address ⟨w, hn⟩).isLt
    simp [wireRelabel, hn]
    omega
  · simp [wireRelabel, hn]
    omega

/-- Relabeling preserves all wire values when the new inputs implement the address map. -/
theorem relabel_value {n m : ℕ} (address : Fin n → Fin m) (C : Circuit)
    (x : Fin m → Bool) (w : ℕ) :
    ((relabelCircuit address C).wires (List.ofFn x)).getD (wireRelabel address w) false =
      (C.wires (List.ofFn (x ∘ address))).getD w false := by
  let gateMap (g : Gate) := ({ op := g.op, inputs := g.inputs.map (wireRelabel address) } : Gate)
  let step (ws : List Bool) (g : Gate) := ws ++ [g.op.eval (g.inputs.map fun i => ws.getD i false)]
  have replay (gs : List Gate) (left right : List Bool)
      (base_le : n ≤ left.length) (offset : right.length + n = left.length + m)
      (agree : ∀ u, right.getD (wireRelabel address u) false = left.getD u false) :
      ∀ u, ((gs.map gateMap).foldl step right).getD (wireRelabel address u) false =
        (gs.foldl step left).getD u false := by
    induction gs generalizing left right with
    | nil => exact agree
    | cons g gs ih =>
        simp only [List.map_cons, List.foldl_cons]
        apply ih
        · simp [step]
          omega
        · simp [step]
          omega
        · intro u
          have same_value : (gateMap g).op.eval
              ((gateMap g).inputs.map fun i => right.getD i false) =
              g.op.eval (g.inputs.map fun i => left.getD i false) := by
            simp only [gateMap, List.map_map]
            congr 1
            exact List.map_congr_left (fun i _ => agree i)
          simp only [step, same_value]
          rcases Nat.lt_trichotomy u left.length with before | here | after
          · have new_before : wireRelabel address u < right.length := by
              by_cases small : u < n
              · have := (address ⟨u, small⟩).isLt
                simp [wireRelabel, small]
                omega
              · simp [wireRelabel, small]
                omega
            rw [List.getD_append _ _ _ _ new_before, List.getD_append _ _ _ _ before]
            exact agree u
          · have new_here : wireRelabel address u = right.length := by
              simp [wireRelabel, show ¬ u < n by omega]
              omega
            rw [new_here, here, List.getD_append_right _ _ _ _ (by omega),
              List.getD_append_right _ _ _ _ (by omega)]
            simp
          · have new_after : right.length + 1 ≤ wireRelabel address u := by
              simp [wireRelabel, show ¬ u < n by omega]
              omega
            rw [List.getD_eq_default _ _ (by simp; omega),
              List.getD_eq_default _ _ (by simp; omega)]
  change ((C.gates.map gateMap).foldl step (List.ofFn x)).getD _ false =
    (C.gates.foldl step (List.ofFn (x ∘ address))).getD _ false
  apply replay
  · simp
  · simp [Nat.add_comm]
  · intro u
    by_cases small : u < n
    · simp [wireRelabel, small, List.getD_eq_getElem?_getD,
        (address ⟨u, small⟩).isLt, Function.comp_def]
    · rw [List.getD_eq_default _ _ (by simp [wireRelabel, small]),
        List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt small)]

end PEqualNP.Outside.L_lib_2098_aux


namespace PEqualNP.Outside.L_lib_2098_aux

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity.NestedCover (ReadsBack)
open PEqualNP.MetaComplexity (FanInTwo)

/-- A pair of truth tables realized by two taps of one circuit within the gate budget. -/
def joined (n s : ℕ) (F : (Fin n → Bool) → Bool × Bool) : Prop :=
  ∃ C : Circuit, FanInTwo C ∧ ReadsBack (n + 2) C ∧ C.size ≤ s ∧
    ∃ p q : Fin (n + 2 + C.size), ∀ x : Fin n → Bool,
      let w := C.wires (List.ofFn x ++ [false, true])
      (w.getD p.val false, w.getD q.val false) = F x

/-- Substituting addresses or the false input preserves the two-output budget. -/
theorem joined_substitute {n m s : ℕ} {F : (Fin n → Bool) → Bool × Bool}
    (j : joined n s F) (σ : Fin n → Option (Fin m)) :
    joined m s (fun y => F (fun i => (σ i).elim false y)) := by
  obtain ⟨C, fan, back, size, p, q, values⟩ := j
  let address : Fin (n + 2) → Fin (m + 2) := Fin.append
    (fun i => (σ i).elim ⟨m, by omega⟩ (Fin.castAdd 2)) (Fin.natAdd m)
  let D := relabelCircuit address C
  have same_size : D.size = C.size := by simp [D, relabelCircuit, Circuit.size]
  have wire_p : wireRelabel address p < m + 2 + D.size := by
    rw [same_size]
    exact relabel_wire_lt address p.isLt
  have wire_q : wireRelabel address q < m + 2 + D.size := by
    rw [same_size]
    exact relabel_wire_lt address q.isLt
  refine ⟨D, relabel_fanin address fan, relabel_readsBack address back, same_size ▸ size,
    ⟨_, wire_p⟩, ⟨_, wire_q⟩, ?_⟩
  intro y
  let newIn : Fin (m + 2) → Bool := Fin.append y (fun i => decide (i.val = 1))
  have shape (k : ℕ) (x : Fin k → Bool) :
      List.ofFn (Fin.append x (fun i : Fin 2 => decide (i.val = 1))) =
        List.ofFn x ++ [false, true] := by
    simp only [List.ofFn_add, Fin.append_left', Fin.append_right]
    rfl
  have input_comp : newIn ∘ address =
      Fin.append (fun i : Fin n => (σ i).elim false y)
        (fun i : Fin 2 => decide (i.val = 1)) := by
    funext i
    induction i using Fin.addCases with
    | left i =>
        cases h : σ i with
        | none =>
            have hm : (⟨m, by omega⟩ : Fin (m + 2)) = Fin.natAdd m (0 : Fin 2) := rfl
            simp [newIn, address, h, hm]
        | some a => simp [newIn, address, h]
    | right i => simp [newIn, address]
  rw [← shape m y]
  change ((D.wires (List.ofFn newIn)).getD (wireRelabel address p) false,
    (D.wires (List.ofFn newIn)).getD (wireRelabel address q) false) = _
  rw [show (D.wires (List.ofFn newIn)).getD (wireRelabel address p) false =
      (C.wires (List.ofFn (newIn ∘ address))).getD p false from relabel_value address C newIn p,
    show (D.wires (List.ofFn newIn)).getD (wireRelabel address q) false =
      (C.wires (List.ofFn (newIn ∘ address))).getD q false from relabel_value address C newIn q,
    input_comp, shape]
  exact values _

/-- A function is unchanged if a single inessential address is replaced. -/
theorem invariant_update {n : ℕ} {R : Type*} (F : (Fin n → Bool) → R)
    {i : Fin n} (not_essential : i ∉ essential F) (x : Fin n → Bool) (b : Bool) :
    F (Function.update x i b) = F x := by
  classical
  by_cases same : b = x i
  · simp [same]
  · have opposite : b = !(x i) := by cases b <;> cases h : x i <;> simp_all
    rw [opposite]
    by_contra changed
    exact not_essential (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, Ne.symm changed⟩⟩)

/-- The essential addresses determine all function values. -/
theorem agree_essential {n : ℕ} {R : Type*} (F : (Fin n → Bool) → R)
    {x y : Fin n → Bool} (same : ∀ i ∈ essential F, x i = y i) : F x = F y := by
  classical
  have change (S : Finset (Fin n)) :
      F (fun i => if i ∈ S then y i else x i) = F x := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert j S hj ih =>
        let z := fun i => if i ∈ S then y i else x i
        have next : (fun i => if i ∈ insert j S then y i else x i) =
            Function.update z j (y j) := by
          funext i
          by_cases h : i = j <;> simp [h, z, Function.update_of_ne]
        rw [next]
        have h : F (Function.update z j (y j)) = F z := by
          by_cases j_ess : j ∈ essential F
          · have hj_eq : y j = z j := by simpa [z, hj] using (same j j_ess).symm
            simp [hj_eq]
          · exact invariant_update F j_ess z (y j)
        exact h.trans ih
  simpa using (change Finset.univ).symm

end PEqualNP.Outside.L_lib_2098_aux


namespace PEqualNP.Outside.L_lib_2098_aux

/-- Invert an address embedding on its image and use no address elsewhere. -/
noncomputable def inverseAddress {k n : ℕ} (e : Fin k ↪ Fin n) (j : Fin n) :
    Option (Fin k) := by
  classical
  exact if h : ∃ i, e i = j then some h.choose else none

/-- A chosen representative for each address subset, in increasing order. -/
def supportEmbedding {n : ℕ} (S : Finset (Fin n)) : Fin S.card ↪ Fin n :=
  (S.orderIsoOfFin rfl).toEquiv.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩

/-- The range of the support embedding is exactly the specified set. -/
theorem mem_supportEmbedding {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    (∃ j, supportEmbedding S j = i) ↔ i ∈ S := by
  constructor
  · rintro ⟨j, rfl⟩
    exact (S.orderIsoOfFin rfl j).property
  · intro hi
    let j := (S.orderIsoOfFin rfl).symm ⟨i, hi⟩
    exact ⟨j, congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)⟩

/-- Projection inserts false at every unavailable address. -/
noncomputable def project {k n : ℕ} {R : Type*} (e : Fin k ↪ Fin n)
    (F : (Fin n → Bool) → R) : (Fin k → Bool) → R :=
  fun y => F (fun i => (inverseAddress e i).elim false y)

/-- Extend a function by ignoring all addresses outside an embedding. -/
def extend {k n : ℕ} {R : Type*} (e : Fin k ↪ Fin n)
    (f : (Fin k → Bool) → R) : (Fin n → Bool) → R :=
  fun x => f (x ∘ e)

/-- The inverse address map recovers every input of the embedding. -/
@[simp] theorem inverseAddress_apply {k n : ℕ} (e : Fin k ↪ Fin n) (i : Fin k) :
    inverseAddress e (e i) = some i := by
  classical
  simp [inverseAddress]

/-- Extending and projecting along the same input embedding cancels. -/
theorem project_extend {k n : ℕ} {R : Type*} (e : Fin k ↪ Fin n)
    (f : (Fin k → Bool) → R) : project e (extend e f) = f := by
  funext y
  unfold project extend
  congr 1
  funext i
  simp

/-- Restricting to the essential addresses and extending again preserves the table. -/
theorem extend_project {n : ℕ} {R : Type*} (F : (Fin n → Bool) → R)
    (S : Finset (Fin n)) (h : essential F ⊆ S) :
    extend (supportEmbedding S) (project (supportEmbedding S) F) = F := by
  funext x
  change F (fun i => (inverseAddress (supportEmbedding S) i).elim false
    (x ∘ supportEmbedding S)) = F x
  apply agree_essential F
  intro i hi
  obtain ⟨j, rfl⟩ := (mem_supportEmbedding S i).mpr (h hi)
  simp [Function.comp_def]

/-- Essentiality is preserved exactly at the embedded addresses. -/
theorem essential_extend {k n : ℕ} {R : Type*} (e : Fin k ↪ Fin n)
    (f : (Fin k → Bool) → R) :
    essential (extend e f) = (essential f).image e := by
  classical
  have flip (x : Fin n → Bool) (i : Fin k) :
      Function.update x (e i) (!(x (e i))) ∘ e =
        Function.update (x ∘ e) i (!((x ∘ e) i)) := by
    funext j
    by_cases h : j = i
    · subst j
      simp [Function.comp_def]
    · have h' : e j ≠ e i := fun eq => h (e.injective eq)
      simp [Function.comp_def, Function.update_of_ne h, Function.update_of_ne h']
  ext i
  constructor
  · intro hi
    obtain ⟨x, changes⟩ : ∃ x, extend e f x ≠
        extend e f (Function.update x i (!(x i))) := by simpa [essential] using hi
    by_cases exists_preimage : ∃ j, e j = i
    · obtain ⟨j, rfl⟩ := exists_preimage
      apply Finset.mem_image.mpr
      refine ⟨j, ?_, rfl⟩
      simp only [extend, flip] at changes
      simpa [essential] using ⟨x ∘ e, changes⟩
    · exfalso
      apply changes
      unfold extend
      congr 1
      funext j
      exact (Function.update_of_ne (fun eq => exists_preimage ⟨j, eq⟩) ..).symm
  · rintro hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨x, changes⟩ : ∃ x, f x ≠
        f (Function.update x j (!(x j))) := by simpa [essential] using hj
    let y : Fin n → Bool := fun i => (inverseAddress e i).elim false x
    have comp : y ∘ e = x := by funext l; simp [y]
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ⟨y, ?_⟩⟩
    change f (y ∘ e) ≠ f (Function.update y (e j) (!(y (e j))) ∘ e)
    rw [flip, comp]
    exact changes

/-- A pair of tables can be moved to a larger set of addresses at the same budget. -/
theorem joined_extend {k n s : ℕ} {f : (Fin k → Bool) → Bool × Bool}
    (e : Fin k ↪ Fin n) (h : joined k s f) : joined n s (extend e f) :=
  joined_substitute h (fun i => some (e i))

/-- A pair of tables can be restricted to a set of addresses at the same budget. -/
theorem joined_project {k n s : ℕ} {F : (Fin n → Bool) → Bool × Bool}
    (e : Fin k ↪ Fin n) (h : joined n s F) : joined k s (project e F) :=
  joined_substitute h (inverseAddress e)

/-- Projecting to the essential addresses makes every remaining address essential. -/
theorem essential_project_full {n : ℕ} {R : Type*} (F : (Fin n → Bool) → R) :
    essential (project (supportEmbedding (essential F)) F) = Finset.univ := by
  classical
  let S := essential F
  let e := supportEmbedding S
  have equation := essential_extend e (project e F)
  rw [extend_project F S (Finset.Subset.rfl)] at equation
  apply Finset.eq_univ_of_forall
  intro i
  have hi : e i ∈ S := (mem_supportEmbedding S (e i)).mp ⟨i, rfl⟩
  change e i ∈ essential F at hi
  rw [equation] at hi
  obtain ⟨j, hj, same⟩ := Finset.mem_image.mp hi
  exact e.injective same ▸ hj

end PEqualNP.Outside.L_lib_2098_aux


namespace PEqualNP.Outside.L_lib_2098_aux

open scoped BigOperators

abbrev PairTables (n s : ℕ) :=
  {F : (Fin n → Bool) → Bool × Bool // joined n s F}

abbrev FullTables (n s : ℕ) :=
  {F : (Fin n → Bool) → Bool × Bool // joined n s F ∧ essential F = Finset.univ}

abbrev SmallSupports (n s : ℕ) :=
  {S : Finset (Fin n) // S.card ≤ s + 2}

/-- Putting all essential addresses in a canonical order factors a jointly realizable
table pair into its support and a fully supported table pair. -/
noncomputable def factorTables (n s : ℕ) :
    PairTables n s ≃ (Σ S : SmallSupports n s, FullTables S.val.card s) := by
  classical
  let small (F : PairTables n s) : SmallSupports n s := by
    refine ⟨essential F.val, ?_⟩
    obtain ⟨C, fan, back, size, p, q, values⟩ := F.property
    exact (essential_card_le_size fan back p.isLt q.isLt values).trans (by omega)
  let split (F : PairTables n s) :
      Σ S : SmallSupports n s, FullTables S.val.card s :=
    ⟨small F, ⟨project (supportEmbedding (essential F.val)) F.val,
      joined_project _ F.property, essential_project_full F.val⟩⟩
  let glue (p : Σ S : SmallSupports n s, FullTables S.val.card s) :
      PairTables n s :=
    ⟨extend (supportEmbedding p.1.val) p.2.val, joined_extend _ p.2.property.1⟩
  refine ⟨split, glue, ?_, ?_⟩
  · intro F
    exact Subtype.ext (extend_project F.val (essential F.val) Finset.Subset.rfl)
  · rintro ⟨S, G⟩
    let e := supportEmbedding S.val
    let F : PairTables n s := ⟨extend e G.val, joined_extend e G.property.1⟩
    have supp : essential F.val = S.val := by
      change essential (extend e G.val) = S.val
      rw [essential_extend, G.property.2]
      ext i
      simpa only [Finset.mem_image, Finset.mem_univ, true_and] using mem_supportEmbedding S.val i
    have support_eq : small F = S := Subtype.ext supp
    change split F = ⟨S, G⟩
    apply Sigma.ext support_eq
    have align (T : SmallSupports n s) (hT : T = S)
        (full : essential (project (supportEmbedding T.val) F.val) = Finset.univ) :
        HEq (⟨project (supportEmbedding T.val) F.val,
          joined_project _ F.property, full⟩ : FullTables T.val.card s) G := by
      subst T
      apply heq_of_eq
      exact Subtype.ext (project_extend e G.val)
    exact align (small F) support_eq (essential_project_full F.val)

/-- Group the allowed supports by cardinality and count each fiber by a binomial coefficient. -/
theorem sumSmallSupports (n s : ℕ) [Fintype (SmallSupports n s)] (a : ℕ → ℕ) :
    (∑ S : SmallSupports n s, a S.val.card) =
      ∑ j ∈ Finset.range (s + 3), Nat.choose n j * a j := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to'
    (s := (Finset.univ : Finset (SmallSupports n s))) (g := fun S => S.val.card)
    (t := Finset.range (s + 3)) (fun S _ => Finset.mem_range.mpr (by have := S.property; omega)) a]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_const_nat (fun _ _ => rfl)]
  have cardFiber :
      ((Finset.univ : Finset (SmallSupports n s)).filter (fun S => S.val.card = j)).card =
        ((Finset.univ : Finset (Fin n)).powersetCard j).card := by
    let f :
        {S : SmallSupports n s // S.val.card = j} ≃
          {S : Finset (Fin n) // S ∈ (Finset.univ : Finset (Fin n)).powersetCard j} :=
      { toFun := fun S => ⟨S.val.val, Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, S.property⟩⟩
        invFun := fun S => ⟨⟨S.val, by
          rw [(Finset.mem_powersetCard.mp S.property).2]
          have := Finset.mem_range.mp hj
          omega⟩, (Finset.mem_powersetCard.mp S.property).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    simpa [Fintype.card_subtype] using Fintype.card_congr f
  apply congrArg (fun k : ℕ => k * a j)
  exact cardFiber.trans (by simp [Finset.card_powersetCard])

/-- At a fixed gate budget, the number of jointly realizable table pairs is the binomial
sum of the fully supported counts. -/
theorem binomial_count (n s : ℕ) :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    ((Finset.univ : Finset ((Fin n → Bool) → Bool × Bool)).filter (joined n s)).card =
      ∑ j ∈ Finset.range (s + 3), Nat.choose n j *
        ((Finset.univ : Finset ((Fin j → Bool) → Bool × Bool)).filter
          (fun F => joined j s F ∧ essential F = Finset.univ)).card := by
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  let a (j : ℕ) := Fintype.card (FullTables j s)
  have toCard : ((Finset.univ : Finset ((Fin n → Bool) → Bool × Bool)).filter (joined n s)).card =
      Fintype.card (PairTables n s) := (Fintype.card_subtype (joined n s)).symm
  have fullCard (j : ℕ) : a j =
      ((Finset.univ : Finset ((Fin j → Bool) → Bool × Bool)).filter
        (fun F => joined j s F ∧ essential F = Finset.univ)).card :=
    Fintype.card_subtype (fun F => joined j s F ∧ essential F = Finset.univ)
  have factorCard : Fintype.card (PairTables n s) =
      Fintype.card (Σ S : SmallSupports n s, FullTables S.val.card s) :=
    Fintype.card_congr (factorTables n s)
  have sigmaCard : Fintype.card (Σ S : SmallSupports n s, FullTables S.val.card s) =
      ∑ S : SmallSupports n s, a S.val.card := Fintype.card_sigma
  refine toCard.trans (factorCard.trans (sigmaCard.trans ((sumSmallSupports n s a).trans ?_)))
  exact Finset.sum_congr rfl (fun j _ => congrArg (fun k => Nat.choose n j * k) (fullCard j))

end PEqualNP.Outside.L_lib_2098_aux


namespace PEqualNP.Outside.L_lib_2098_aux

open PEqualNP.CircuitLowerBounds

/-- Count the gates expanded while following the wires requested by an output. -/
def liveGateCount (base : ℕ) : List Gate → Finset ℕ → ℕ
  | [], _ => 0
  | g :: gs, need =>
    liveGateCount base gs (expandWire (base + gs.length) g need) +
      (if base + gs.length ∈ need then 1 else 0)

/-- Following two requests together visits the union of the wires they need. -/
theorem expandWire_union (w : ℕ) (g : Gate) (left right : Finset ℕ) :
    expandWire w g (left ∪ right) = expandWire w g left ∪ expandWire w g right := by
  by_cases hl : w ∈ left <;> by_cases hr : w ∈ right <;>
    ext u <;> by_cases hu : u = w <;> simp [expandWire, hl, hr, hu] <;> grind

/-- Following both outputs to the inputs gives the union of their individual supports. -/
theorem inputWires_union (base : ℕ) (rs : List Gate) (left right : Finset ℕ) :
    inputWires base rs (left ∪ right) =
      inputWires base rs left ∪ inputWires base rs right := by
  induction rs generalizing left right with
  | nil => rfl
  | cons g gs ih => simp only [inputWires, expandWire_union, ih]

/-- At maximum growth, exactly one output uses a gate and its two inputs add one
new live wire without merging the outputs' live sets. -/
theorem split_exact_step {w : ℕ} {g : Gate} {left right : Finset ℕ}
    (disjoint : Disjoint left right) (binary : g.inputs.length ≤ 2)
    (maxGrowth : (expandWire w g (left ∪ right)).card = (left ∪ right).card + 1) :
    Disjoint (expandWire w g left) (expandWire w g right) ∧
    (expandWire w g left).card = left.card + (if w ∈ left then 1 else 0) ∧
    (expandWire w g right).card = right.card + (if w ∈ right then 1 else 0) := by
  have union_card := Finset.card_union_of_disjoint disjoint
  rw [expandWire_union, union_card] at maxGrowth
  have both := Finset.card_union_add_card_inter (expandWire w g left) (expandWire w g right)
  have no_inter : (expandWire w g left ∩ expandWire w g right).card = 0 := by
    by_cases hw : w ∈ left
    · have hnot : w ∉ right := fun h => Finset.disjoint_left.mp disjoint hw h
      rw [show expandWire w g right = right by simp [expandWire, hnot]] at both maxGrowth ⊢
      have := expandWire_card w g left binary
      omega
    · rw [show expandWire w g left = left by simp [expandWire, hw]] at both maxGrowth ⊢
      have := expandWire_card w g right binary
      omega
  have separated : Disjoint (expandWire w g left) (expandWire w g right) :=
    Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp no_inter)
  refine ⟨separated, ?_, ?_⟩
  · by_cases hw : w ∈ left
    · have hnot : w ∉ right := fun h => Finset.disjoint_left.mp disjoint hw h
      have out : expandWire w g right = right := by simp [expandWire, hnot]
      rw [out] at both maxGrowth no_inter
      simp only [ite_eq_left hw]
      omega
    · simp [expandWire, hw]
  · by_cases hw : w ∈ right
    · have hnot : w ∉ left := fun h => Finset.disjoint_left.mp disjoint h hw
      have out : expandWire w g left = left := by simp [expandWire, hnot]
      rw [out] at both maxGrowth no_inter
      simp only [ite_eq_left hw]
      omega
    · simp [expandWire, hw]

/-- Equality in the fan-in bound separates the two sets of live inputs, and each
output uses one fewer gate than its number of live inputs when started from one wire. -/
theorem split_exact {base : ℕ} {rs : List Gate} {left right : Finset ℕ}
    (disjoint : Disjoint left right) (binary : ∀ g ∈ rs, g.inputs.length ≤ 2)
    (maxGrowth : (inputWires base rs (left ∪ right)).card = (left ∪ right).card + rs.length) :
    Disjoint (inputWires base rs left) (inputWires base rs right) ∧
    (inputWires base rs left).card = left.card + liveGateCount base rs left ∧
    (inputWires base rs right).card = right.card + liveGateCount base rs right := by
  induction rs generalizing left right with
  | nil => simpa [inputWires, liveGateCount] using disjoint
  | cons g gs ih =>
      let w := base + gs.length
      have tail_binary : ∀ h ∈ gs, h.inputs.length ≤ 2 :=
        fun h hh => binary h (List.mem_cons_of_mem _ hh)
      have initial := expandWire_card w g (left ∪ right) (binary g (by simp))
      have tail := inputWires_card base gs (expandWire w g (left ∪ right)) tail_binary
      change (inputWires base gs (expandWire w g (left ∪ right))).card =
        (left ∪ right).card + (gs.length + 1) at maxGrowth
      have exact_initial : (expandWire w g (left ∪ right)).card = (left ∪ right).card + 1 := by
        omega
      obtain ⟨disj, lcount, rcount⟩ := split_exact_step disjoint (binary g (by simp)) exact_initial
      have tail_exact : (inputWires base gs (expandWire w g left ∪ expandWire w g right)).card =
          (expandWire w g left ∪ expandWire w g right).card + gs.length := by
        rw [← expandWire_union, maxGrowth, exact_initial]
        omega
      obtain ⟨disj', lcount', rcount'⟩ := ih disj tail_binary tail_exact
      refine ⟨disj', ?_, ?_⟩
      · change (inputWires base gs (expandWire w g left)).card =
          left.card + (liveGateCount base gs (expandWire w g left) +
            (if w ∈ left then 1 else 0))
        omega
      · change (inputWires base gs (expandWire w g right)).card =
          right.card + (liveGateCount base gs (expandWire w g right) +
            (if w ∈ right then 1 else 0))
        omega

end PEqualNP.Outside.L_lib_2098_aux


namespace PEqualNP.Outside.L_lib_2098_aux

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity.NestedCover (ReadsBack gateAt)
open PEqualNP.MetaComplexity (FanInTwo)

/-- Appending one gate preserves every existing wire and evaluates the appended gate
against the existing wire list. -/
theorem evaluate_append (gs : List Gate) (g : Gate) (x : List Bool) :
    evaluateGates (gs ++ [g]) x =
      let w := evaluateGates gs x
      w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)] := by
  simp [evaluateGates, List.foldl_append]

/-- Every input of an existing gate is preserved when a gate is appended. -/
theorem gateAt_append_left (gs : List Gate) (g : Gate) {j : ℕ} (hj : j < gs.length) :
    gateAt ⟨gs ++ [g], 0⟩ j = gateAt ⟨gs, 0⟩ j := by
  exact List.getD_append _ _ _ _ hj

/-- At the old gate count, appending a gate creates exactly that gate. -/
theorem gateAt_append_last (gs : List Gate) (g : Gate) :
    gateAt ⟨gs ++ [g], 0⟩ gs.length = g := by
  change (gs ++ [g]).getD gs.length _ = g
  rw [List.getD_append_right _ _ _ _ le_rfl]
  simp

/-- Delete gates outside the requested output cones, retaining the exact requested
wire functions and changing wire numbers to reflect the shorter gate list. -/
theorem prune_requested {base : ℕ} (rs : List Gate) (need : Finset ℕ)
    (fan : FanInTwo ⟨rs.reverse, 0⟩) (back : ReadsBack base ⟨rs.reverse, 0⟩)
    (bound : ∀ i ∈ need, i < base + rs.length) :
    ∃ (gs : List Gate) (reindex : ℕ → ℕ),
      FanInTwo ⟨gs, 0⟩ ∧ ReadsBack base ⟨gs, 0⟩ ∧
      gs.length = liveGateCount base rs need ∧
      (∀ i ∈ need, reindex i < base + gs.length) ∧
      ∀ x : List Bool, x.length = base → ∀ i ∈ need,
        (evaluateGates gs x).getD (reindex i) false =
          (evaluateGates rs.reverse x).getD i false := by
  classical
  induction rs generalizing need with
  | nil =>
      exact ⟨[], id, fan, back, rfl, bound, fun _ _ _ _ => rfl⟩
  | cons g rs ih =>
      let endWire := base + rs.length
      have tail_fan : FanInTwo ⟨rs.reverse, 0⟩ :=
        fun h hh => fan h (by simp [List.reverse_cons, hh])
      have tail_back : ReadsBack base ⟨rs.reverse, 0⟩ := by
        intro j hj i hi
        have hj' : j < ((g :: rs).reverse).length := by simp at hj ⊢; omega
        exact back j hj' i (by rwa [List.reverse_cons, gateAt_append_left _ _ hj])
      have this_fan := fan g (by simp)
      have this_back : ∀ i ∈ g.inputs, i < endWire := by
        intro i hi
        have hg := back rs.length (by simp) i
        apply hg
        rwa [List.reverse_cons, show rs.length = rs.reverse.length by simp, gateAt_append_last]
      by_cases last_requested : endWire ∈ need
      · let oldNeed := need.erase endWire ∪ g.inputs.toFinset
        have prior_bound : ∀ i ∈ oldNeed, i < base + rs.length := by
          intro i hi
          simp only [oldNeed, Finset.mem_union, Finset.mem_erase, List.mem_toFinset] at hi
          rcases hi with ⟨ne, mem⟩ | input
          · have := bound i mem
            change i < endWire + 1 at this
            exact Nat.lt_of_le_of_ne (by omega) ne
          · exact this_back i input
        obtain ⟨prior, rename, old_fan, old_back, old_size, rename_bound, same⟩ :=
          ih oldNeed tail_fan tail_back prior_bound
        let gate : Gate := ⟨g.op, g.inputs.map rename⟩
        let gs := prior ++ [gate]
        let index (i : ℕ) := if i = endWire then base + prior.length else rename i
        refine ⟨gs, index, ?_, ?_, ?_, ?_, ?_⟩
        · intro h hh
          rcases List.mem_append.mp hh with hold | hnew
          · exact old_fan h hold
          · have : h = gate := by simpa using hnew
            subst h
            exact ⟨this_fan.1, by simpa [gate] using this_fan.2⟩
        · intro j hj i hi
          by_cases hprior : j < prior.length
          · exact old_back j hprior i (by rwa [gateAt_append_left _ _ hprior] at hi)
          · have same_index : j = prior.length := by simp [gs] at hj; omega
            subst j
            rw [gateAt_append_last] at hi
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hi
            exact rename_bound w (by simp [oldNeed, hw])
        · simp only [gs, List.length_append, List.length_singleton]
          rw [old_size]
          change _ = liveGateCount base rs (expandWire endWire g need) +
            (if endWire ∈ need then 1 else 0)
          simp only [expandWire, ite_eq_left last_requested, oldNeed]
        · intro i hi
          by_cases eq : i = endWire
          · simp [index, eq, gs]
          · have hlt := rename_bound i (by simp [oldNeed, hi, eq])
            simp [index, eq, gs]
            omega
        · intro x hx i hi
          have hp : (evaluateGates prior x).length = base + prior.length := by
            simp [evaluateGates_length, hx]
          have hr : (evaluateGates rs.reverse x).length = endWire := by
            simp [evaluateGates_length, hx, endWire]
          rw [List.reverse_cons]
          change (evaluateGates (prior ++ [gate]) x).getD (index i) false =
            (evaluateGates (rs.reverse ++ [g]) x).getD i false
          simp only [evaluate_append]
          by_cases eq : i = endWire
          · subst i
            have mapped : gate.inputs.map (fun j => (evaluateGates prior x).getD j false) =
                g.inputs.map (fun j => (evaluateGates rs.reverse x).getD j false) := by
              simp only [gate, List.map_map]
              exact List.map_congr_left (fun j hj => same x hx j (by simp [oldNeed, hj]))
            simp only [index, ite_true]
            rw [List.getD_append_right _ _ _ _ hp.le, List.getD_append_right _ _ _ _ hr.le,
              hp, hr]
            simp only [Nat.sub_self]
            change gate.op.eval (gate.inputs.map (fun j => (evaluateGates prior x).getD j false)) =
              g.op.eval (g.inputs.map (fun j => (evaluateGates rs.reverse x).getD j false))
            rw [mapped]
          · have orig_bound : i < (evaluateGates rs.reverse x).length := by
              have h := bound i hi
              rw [hr]
              change i < endWire + 1 at h
              omega
            have old_mem : i ∈ oldNeed := by simp [oldNeed, hi, eq]
            have new_bound : rename i < (evaluateGates prior x).length := by
              rw [hp]
              exact rename_bound i old_mem
            simp only [index, ite_eq_right eq]
            rw [List.getD_append _ _ _ _ new_bound, List.getD_append _ _ _ _ orig_bound]
            exact same x hx i old_mem
      · have prior_bound : ∀ i ∈ need, i < base + rs.length := by
          intro i hi
          have h := bound i hi
          have unequal : i ≠ endWire := fun eq => last_requested (eq ▸ hi)
          change i < endWire + 1 at h
          omega
        obtain ⟨gs, rename, hfan, hback, count, renamed, same⟩ :=
          ih need tail_fan tail_back prior_bound
        refine ⟨gs, rename, hfan, hback, ?_, renamed, ?_⟩
        · change _ = liveGateCount base rs (expandWire endWire g need) +
            (if endWire ∈ need then 1 else 0)
          simpa only [expandWire, ite_eq_right last_requested, Nat.add_zero] using count
        · intro x hx i hi
          rw [List.reverse_cons, evaluate_append, List.getD_append _ _ _ _]
          · exact same x hx i hi
          · simpa [evaluateGates_length, hx] using prior_bound i hi

end PEqualNP.Outside.L_lib_2098_aux


namespace PEqualNP.Outside.L_lib_2098_aux

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity.NestedCover (ReadsBack gateAt)
open PEqualNP.MetaComplexity (FanInTwo)

/-- A single realized output can be used as both taps without adding gates. -/
def diagonal {n : ℕ} (f : (Fin n → Bool) → Bool) : (Fin n → Bool) → Bool × Bool :=
  fun x => (f x, f x)

@[simp] theorem essential_diagonal {n : ℕ} (f : (Fin n → Bool) → Bool) :
    essential (diagonal f) = essential f := by
  classical
  ext i
  simp [essential, diagonal]

/-- The essential addresses of the pair are exactly those essential to either component. -/
theorem essential_pair {n : ℕ} (f g : (Fin n → Bool) → Bool) :
    essential (fun x => (f x, g x)) = essential f ∪ essential g := by
  classical
  ext i
  simp only [essential, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
    ne_eq, Prod.mk.injEq, not_and_or, exists_or]

/-- A circuit output can be realized using the gates found by sweeping backwards
from that output alone. -/
theorem individual_joined {n : ℕ} {C : Circuit} {p : ℕ} (fan : FanInTwo C)
    (back : ReadsBack (n + 2) C) (hp : p < n + 2 + C.size)
    (f : (Fin n → Bool) → Bool)
    (read : ∀ x, (C.wires (List.ofFn x ++ [false, true])).getD p false = f x) :
    joined n (liveGateCount (n + 2) C.gates.reverse {p}) (diagonal f) := by
  have bounds : ∀ i ∈ ({p} : Finset ℕ), i < n + 2 + C.gates.reverse.length := by
    intro i hi
    have eq := Finset.mem_singleton.mp hi
    simpa [eq, Circuit.size] using hp
  obtain ⟨gs, rename, hfan, hback, count, newRange, value⟩ :=
    prune_requested C.gates.reverse {p} (by simpa [FanInTwo] using fan)
      (by simpa [ReadsBack, gateAt] using back) bounds
  let D : Circuit := ⟨gs, 0⟩
  let tap : Fin (n + 2 + D.size) := ⟨rename p, newRange p (by simp)⟩
  refine ⟨D, hfan, hback, count.le, tap, tap, ?_⟩
  intro x
  have h := value (List.ofFn x ++ [false, true]) (by simp) p (by simp)
  have f_eq : (D.wires (List.ofFn x ++ [false, true])).getD tap false =
      (C.wires (List.ofFn x ++ [false, true])).getD p false := by
    simpa [List.reverse_reverse, evaluateGates, Circuit.wires, D, tap] using h
  exact Prod.ext (f_eq.trans (read x)) (f_eq.trans (read x))

/-- At the maximum possible support, the two component functions have disjoint
nonempty supports and each can be computed with its support size minus one gates. -/
theorem maximal_support_split {s : ℕ} {f g : (Fin (s + 2) → Bool) → Bool}
    (j : joined (s + 2) s (fun x => (f x, g x)))
    (full : essential (fun x => (f x, g x)) = Finset.univ) :
    Disjoint (essential f) (essential g) ∧ (essential f ∪ essential g) = Finset.univ ∧
    (essential f).Nonempty ∧ (essential g).Nonempty ∧
    joined (s + 2) ((essential f).card - 1) (diagonal f) ∧
    joined (s + 2) ((essential g).card - 1) (diagonal g) := by
  classical
  obtain ⟨C, fan, back, size, p, q, values⟩ := j
  let base := s + 2 + 2
  let rs := C.gates.reverse
  let left : Finset ℕ := {p.val}
  let right : Finset ℕ := {q.val}
  let l := inputWires base rs left
  let r := inputWires base rs right
  let A := (essential f).image Fin.val
  let B := (essential g).image Fin.val
  have readLeft (x : Fin (s + 2) → Bool) :
      (C.wires (List.ofFn x ++ [false, true])).getD p.val false = f x :=
    congrArg (fun z : Bool × Bool => z.1) (values x)
  have readRight (x : Fin (s + 2) → Bool) :
      (C.wires (List.ofFn x ++ [false, true])).getD q.val false = g x :=
    congrArg (fun z : Bool × Bool => z.2) (values x)
  have hA : A ⊆ l := by
    have diag : ∀ x : Fin (s + 2) → Bool,
        let w := C.wires (List.ofFn x ++ [false, true])
        (w.getD p.val false, w.getD p.val false) = diagonal f x := by
      intro x
      exact Prod.ext (readLeft x) (readLeft x)
    simpa [A, l, base, rs, left] using essential_live back p.isLt p.isLt diag
  have hB : B ⊆ r := by
    have diag : ∀ x : Fin (s + 2) → Bool,
        let w := C.wires (List.ofFn x ++ [false, true])
        (w.getD q.val false, w.getD q.val false) = diagonal g x := by
      intro x
      exact Prod.ext (readRight x) (readRight x)
    simpa [B, r, base, rs, right] using essential_live back q.isLt q.isLt diag
  have images :
      A ∪ B = (Finset.univ : Finset (Fin (s + 2))).image Fin.val := by
    change (essential f).image Fin.val ∪ (essential g).image Fin.val = _
    rw [← Finset.image_union, ← essential_pair, full]
  have binary : ∀ h ∈ rs, h.inputs.length ≤ 2 :=
    fun h hh => (fan h (List.mem_reverse.mp hh)).2
  have grow := inputWires_card base rs (left ∪ right) binary
  have lower : s + 2 ≤ (inputWires base rs (left ∪ right)).card := by
    rw [inputWires_union]
    have h := Finset.card_le_card (Finset.union_subset_union hA hB)
    rw [images, Finset.card_image_of_injective _ Fin.val_injective] at h
    simpa using h
  have roots : p.val ≠ q.val := by
    intro eq
    have counted : (left ∪ right).card = 1 := by simp [left, right, eq]
    have len : rs.length = C.size := by simp [rs, Circuit.size]
    omega
  have root_count : (left ∪ right).card = 2 := by simp [left, right, roots]
  have len : rs.length = C.size := by simp [rs, Circuit.size]
  have grown : (inputWires base rs (left ∪ right)).card = (left ∪ right).card + rs.length := by
    omega
  obtain ⟨apart, leftCount, rightCount⟩ := split_exact
    (show Disjoint left right by simp [left, right, roots]) binary grown
  have same_union : A ∪ B = l ∪ r := by
    apply Finset.eq_of_subset_of_card_le (Finset.union_subset_union hA hB)
    change (inputWires base rs left ∪ inputWires base rs right).card ≤ (A ∪ B).card
    rw [← inputWires_union, grown, root_count, len, images,
      Finset.card_image_of_injective _ Fin.val_injective]
    simp
    omega
  have same_left : A = l := by
    apply Finset.Subset.antisymm hA
    intro i hi
    have hi' : i ∈ A ∪ B := by rw [same_union]; exact Finset.mem_union_left _ hi
    rcases Finset.mem_union.mp hi' with yes | no
    · exact yes
    · exact (Finset.disjoint_left.mp apart hi (hB no)).elim
  have same_right : B = r := by
    apply Finset.Subset.antisymm hB
    intro i hi
    have hi' : i ∈ A ∪ B := by rw [same_union]; exact Finset.mem_union_right _ hi
    rcases Finset.mem_union.mp hi' with no | yes
    · exact (Finset.disjoint_left.mp apart (hA no) hi).elim
    · exact yes
  have count_left : (essential f).card = 1 + liveGateCount base rs left := by
    rw [← Finset.card_image_of_injective (essential f) Fin.val_injective]
    change A.card = _
    rw [same_left]
    simpa [l, left] using leftCount
  have count_right : (essential g).card = 1 + liveGateCount base rs right := by
    rw [← Finset.card_image_of_injective (essential g) Fin.val_injective]
    change B.card = _
    rw [same_right]
    simpa [r, right] using rightCount
  refine ⟨?_, ?_, Finset.card_pos.mp (by omega), Finset.card_pos.mp (by omega), ?_, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro i hf hg
    exact Finset.disjoint_left.mp apart (hA (Finset.mem_image_of_mem _ hf))
      (hB (Finset.mem_image_of_mem _ hg))
  · rwa [essential_pair] at full
  · have fbudget := individual_joined fan back p.isLt f readLeft
    change joined (s + 2) (liveGateCount base rs left) (diagonal f) at fbudget
    rwa [count_left, Nat.add_sub_cancel_left]
  · have gbudget := individual_joined fan back q.isLt g readRight
    change joined (s + 2) (liveGateCount base rs right) (diagonal g) at gbudget
    rwa [count_right, Nat.add_sub_cancel_left]

end PEqualNP.Outside.L_lib_2098_aux


namespace PEqualNP.Outside.L_lib_2098_aux

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity.NestedCover (ReadsBack gateAt)
open PEqualNP.MetaComplexity (FanInTwo)

/-- A list can be reconstructed by reading its in-bounds indices. -/
theorem ofFn_read {n : ℕ} (x : List Bool) (hx : x.length = n) :
    (List.ofFn fun i : Fin n => x.getD i.val false) = x := by
  subst n
  convert List.ofFn_get x using 1
  apply congrArg List.ofFn
  funext i
  exact List.getD_eq_getElem _ _ i.isLt

/-- Evaluating a gate list keeps all pre-existing wires unchanged. -/
theorem evaluate_keep (gs : List Gate) (ws : List Bool) (v : ℕ) (hv : v < ws.length) :
    (evaluateGates gs ws).getD v false = ws.getD v false := by
  induction gs generalizing ws with
  | nil => rfl
  | cons g gs ih =>
      unfold evaluateGates
      rw [List.foldl_cons]
      change (evaluateGates gs (ws ++ [g.op.eval (g.inputs.map fun i => ws.getD i false)])).getD
         v false = _
      rw [ih _ (by simp; omega), List.getD_append _ _ _ _ hv]

/-- Two separately computed outputs can be combined with the sum of their gate budgets. -/
theorem joined_merge {n s t : ℕ} {F G : (Fin n → Bool) → Bool × Bool}
    (jF : joined n s F) (jG : joined n t G) :
    joined n (s + t) (fun x => ((F x).1, (G x).2)) := by
  obtain ⟨C, fanC, backC, sizeC, p, _, valueC⟩ := jF
  obtain ⟨D, fanD, backD, sizeD, _, q, valueD⟩ := jG
  let base := n + 2
  let address : Fin base → Fin (base + C.size) := Fin.castAdd C.size
  let D' := relabelCircuit address D
  let E : Circuit := ⟨C.gates ++ D'.gates, 0⟩
  have sizeD' : D'.size = D.size := by simp [D', relabelCircuit, Circuit.size]
  have sizeE : E.size = C.size + D.size := by
    simp only [E, Circuit.size, List.length_append]
    change C.size + D'.size = C.size + D.size
    rw [sizeD']
  have fanE : FanInTwo E := by
    intro g hg
    rcases List.mem_append.mp hg with hc | hd
    · exact fanC g hc
    · exact relabel_fanin address fanD g hd
  have backE : ReadsBack base E := by
    intro j hj i hi
    by_cases earlier : j < C.size
    · change i ∈ (((C.gates ++ D'.gates).getD j _)).inputs at hi
      rw [List.getD_append _ _ _ _ earlier] at hi
      exact backC j earlier i hi
    · have hge : C.size ≤ j := by omega
      change i ∈ (((C.gates ++ D'.gates).getD j _)).inputs at hi
      rw [List.getD_append_right _ _ _ _ hge] at hi
      have jlt : j - C.size < D'.size := by
        change j < (C.gates ++ D'.gates).length at hj
        simp only [List.length_append, ← show C.size = C.gates.length from rfl,
          ← show D'.size = D'.gates.length from rfl] at hj
        omega
      have shifted := relabel_readsBack address backD (j - C.size) jlt i hi
      omega
  have p_lt : p.val < n + 2 + E.size := by
    rw [sizeE]
    have := p.isLt
    omega
  have q_lt : wireRelabel address q.val < n + 2 + E.size := by
    rw [sizeE, ← Nat.add_assoc]
    exact relabel_wire_lt address q.isLt
  refine ⟨E, fanE, backE, by omega, ⟨p.val, p_lt⟩, ⟨_, q_lt⟩, ?_⟩
  intro x
  let input := List.ofFn x ++ [false, true]
  let prefixWires := C.wires input
  have input_len : input.length = base := by simp [input, base]
  have prefix_len : prefixWires.length = base + C.size := by
    exact (evaluateGates_length C.gates input).trans (by rw [input_len]; rfl)
  let prefixIn : Fin (base + C.size) → Bool := fun i => prefixWires.getD i.val false
  have prefix_expr : List.ofFn prefixIn = prefixWires := ofFn_read _ prefix_len
  have orig_expr : List.ofFn (prefixIn ∘ address) = input := by
    have same : (prefixIn ∘ address) = fun i : Fin base => input.getD i.val false := by
      funext i
      change prefixWires.getD i.val false = input.getD i.val false
      exact evaluate_keep C.gates input i.val (by simp [input_len])
    rw [same]
    exact ofFn_read _ input_len
  have wireExpr : E.wires input = D'.wires prefixWires := by
    simp [E, prefixWires, Circuit.wires, List.foldl_append]
  apply Prod.ext
  · change (E.wires input).getD p.val false = (F x).1
    rw [wireExpr]
    exact (evaluate_keep D'.gates prefixWires p.val (by simp [prefix_len, base])).trans
      (congrArg Prod.fst (valueC x))
  · change (E.wires input).getD (wireRelabel address q.val) false = (G x).2
    rw [wireExpr, ← prefix_expr]
    have eq := relabel_value address D prefixIn q.val
    rw [orig_expr] at eq
    exact eq.trans (congrArg Prod.snd (valueD x))

end PEqualNP.Outside.L_lib_2098_aux


namespace PEqualNP.Outside.L_lib_2098_aux

open scoped BigOperators

abbrev RootTables (n : ℕ) :=
  {f : (Fin n → Bool) → Bool // essential f = Finset.univ ∧ joined n (n - 1) (diagonal f)}

abbrev ProperSupports (n : ℕ) :=
  {S : Finset (Fin n) // 0 < S.card ∧ S.card < n}

abbrev RootsOn {n : ℕ} (S : ProperSupports n) :=
  RootTables S.val.card × RootTables S.valᶜ.card

/-- Extending a fully supported table to a specified subset gives that subset as
the resulting set of essential addresses. -/
theorem essential_extend_full {n : ℕ} (S : Finset (Fin n)) (f : (Fin S.card → Bool) → Bool)
    (full : essential f = Finset.univ) :
    essential (extend (supportEmbedding S) f) = S := by
  classical
  rw [essential_extend, full]
  ext i
  simpa only [Finset.mem_image, Finset.mem_univ, true_and] using mem_supportEmbedding S i

/-- A fully supported pair at the maximum address width consists of two independently
realizable single outputs on complementary nonempty address sets. -/
noncomputable def factorMaximal (s : ℕ) :
    FullTables (s + 2) s ≃ (Σ S : ProperSupports (s + 2), RootsOn S) := by
  classical
  let left (F : FullTables (s + 2) s) := fun x => (F.val x).1
  let right (F : FullTables (s + 2) s) := fun x => (F.val x).2
  have split (F : FullTables (s + 2) s) :=
    maximal_support_split (f := left F) (g := right F) F.property.1 F.property.2
  have complement (F : FullTables (s + 2) s) :
      essential (right F) = (essential (left F))ᶜ := by
    obtain ⟨disj, union, _⟩ := split F
    ext i
    rw [Finset.mem_compl]
    constructor
    · exact fun h k => Finset.disjoint_left.mp disj k h
    · intro h
      have total : i ∈ essential (left F) ∪ essential (right F) := by simp [union]
      exact (Finset.mem_union.mp total).resolve_left h
  let support (F : FullTables (s + 2) s) : ProperSupports (s + 2) := by
    refine ⟨essential (left F), Finset.card_pos.mpr (split F).2.2.1, ?_⟩
    have pos := Finset.card_pos.mpr (split F).2.2.2.1
    rw [complement F, Finset.card_compl, Fintype.card_fin] at pos
    omega
  have full_project (S : Finset (Fin (s + 2))) (f : (Fin (s + 2) → Bool) → Bool)
      (hs : essential f = S) :
      essential (project (supportEmbedding S) f) = Finset.univ := by
    subst S
    exact essential_project_full f
  let separate (F : FullTables (s + 2) s) :
      Σ S : ProperSupports (s + 2), RootsOn S := by
    let S := support F
    have leftBudget := (split F).2.2.2.2.1
    have rightBudget := (split F).2.2.2.2.2
    have rightSupport : essential (right F) = S.valᶜ := complement F
    refine ⟨S, ⟨⟨project (supportEmbedding S.val) (left F), essential_project_full _, ?_⟩,
      ⟨project (supportEmbedding S.valᶜ) (right F), full_project _ _ rightSupport, ?_⟩⟩⟩
    · exact joined_project (supportEmbedding S.val) leftBudget
    · rw [rightSupport] at rightBudget
      exact joined_project (supportEmbedding S.valᶜ) rightBudget
  let combine (p : Σ S : ProperSupports (s + 2), RootsOn S) : FullTables (s + 2) s := by
    let S := p.1.val
    let f := extend (supportEmbedding S) p.2.1.val
    let g := extend (supportEmbedding Sᶜ) p.2.2.val
    have fGood : joined (s + 2) (S.card - 1) (diagonal f) :=
      joined_extend _ p.2.1.property.2
    have gGood : joined (s + 2) (Sᶜ.card - 1) (diagonal g) :=
      joined_extend _ p.2.2.property.2
    have budget : S.card - 1 + (Sᶜ.card - 1) = s := by
      rw [Finset.card_compl, Fintype.card_fin]
      have h := p.1.property
      change 0 < S.card ∧ S.card < s + 2 at h
      omega
    refine ⟨fun x => (f x, g x), ?_, ?_⟩
    · simpa only [budget, diagonal] using joined_merge fGood gGood
    · rw [essential_pair, essential_extend_full S _ p.2.1.property.1,
        essential_extend_full Sᶜ _ p.2.2.property.1, Finset.union_compl]
  refine ⟨separate, combine, ?_, ?_⟩
  · intro F
    apply Subtype.ext
    funext x
    apply Prod.ext
    · exact congrFun (extend_project (left F) (support F).val Finset.Subset.rfl) x
    · exact congrFun (extend_project (right F) (support F).valᶜ
        (by rw [complement])) x
  · rintro ⟨S, l, r⟩
    let F := combine ⟨S, l, r⟩
    change separate F = ⟨S, l, r⟩
    have supportEq : support F = S := Subtype.ext (essential_extend_full S.val l.val l.property.1)
    apply Sigma.ext supportEq
    have align (T : ProperSupports (s + 2)) (hT : T = S)
        (L : RootTables T.val.card) (R : RootTables T.valᶜ.card)
        (hL : L.val = project (supportEmbedding T.val) (left F))
        (hR : R.val = project (supportEmbedding T.valᶜ) (right F)) :
        HEq (L, R) (l, r) := by
      subst T
      apply heq_of_eq
      apply Prod.ext
      · exact Subtype.ext (hL.trans (project_extend _ _))
      · exact Subtype.ext (hR.trans (project_extend _ _))
    exact align _ supportEq _ _ rfl rfl

/-- Count the nonempty proper supports grouped by their size minus one. -/
theorem sumProperSupports (s : ℕ) [Fintype (ProperSupports (s + 2))] (a : ℕ → ℕ) :
    (∑ S : ProperSupports (s + 2), a (S.val.card - 1)) =
      ∑ j ∈ Finset.range (s + 1), Nat.choose (s + 2) (j + 1) * a j := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to'
    (s := (Finset.univ : Finset (ProperSupports (s + 2)))) (g := fun S => S.val.card - 1)
    (t := Finset.range (s + 1)) (fun S _ => Finset.mem_range.mpr (by have := S.property; omega)) a]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_const_nat (fun _ _ => rfl)]
  have cardFiber :
      ((Finset.univ : Finset (ProperSupports (s + 2))).filter
        (fun S => S.val.card - 1 = j)).card =
        ((Finset.univ : Finset (Fin (s + 2))).powersetCard (j + 1)).card := by
    let f :
        {S : ProperSupports (s + 2) // S.val.card - 1 = j} ≃
          {S : Finset (Fin (s + 2)) //
            S ∈ (Finset.univ : Finset (Fin (s + 2))).powersetCard (j + 1)} :=
      { toFun := fun S => ⟨S.val.val, Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, by have := S.val.property; have := S.property; omega⟩⟩
        invFun := fun S => ⟨⟨S.val, by
          rw [(Finset.mem_powersetCard.mp S.property).2]
          have := Finset.mem_range.mp hj
          omega⟩, by rw [(Finset.mem_powersetCard.mp S.property).2]; omega⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    simpa [Fintype.card_subtype] using Fintype.card_congr f
  apply congrArg (fun k : ℕ => k * a j)
  exact cardFiber.trans (by simp [Finset.card_powersetCard])

/-- Re-express the two nonempty support sizes using the first size minus one. -/
theorem properSupport_widths {s : ℕ} (S : ProperSupports (s + 2)) :
    S.val.card - 1 + 1 = S.val.card ∧
      s + 1 - (S.val.card - 1) = S.valᶜ.card := by
  have h := S.property
  constructor
  · omega
  · rw [Finset.card_compl, Fintype.card_fin]
    omega

/-- At the largest possible essential support, the pair count is the convolution of
the single-output counts over complementary nonempty supports. -/
theorem maximal_count (s : ℕ) :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    ((Finset.univ : Finset ((Fin (s + 2) → Bool) → Bool × Bool)).filter
      (fun F => joined (s + 2) s F ∧ essential F = Finset.univ)).card =
      ∑ j ∈ Finset.range (s + 1), Nat.choose (s + 2) (j + 1) *
        ((Finset.univ : Finset ((Fin (j + 1) → Bool) → Bool)).filter
          (fun f => essential f = Finset.univ ∧ joined (j + 1) (j + 1 - 1) (diagonal f))).card *
        ((Finset.univ : Finset ((Fin (s + 1 - j) → Bool) → Bool)).filter
          (fun f => essential f = Finset.univ ∧
            joined (s + 1 - j) (s + 1 - j - 1) (diagonal f))).card := by
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  let a (j : ℕ) := Fintype.card (RootTables (j + 1)) * Fintype.card (RootTables (s + 1 - j))
  have cardAt (S : ProperSupports (s + 2)) : Fintype.card (RootsOn S) = a (S.val.card - 1) := by
    obtain ⟨heq, heq'⟩ := properSupport_widths S
    simp only [RootsOn, Fintype.card_prod, a, heq, heq']
  have rootCard (n : ℕ) : Fintype.card (RootTables n) =
      ((Finset.univ : Finset ((Fin n → Bool) → Bool)).filter
        (fun f => essential f = Finset.univ ∧ joined n (n - 1) (diagonal f))).card :=
    Fintype.card_subtype (fun f => essential f = Finset.univ ∧ joined n (n - 1) (diagonal f))
  have toCard :
      ((Finset.univ : Finset ((Fin (s + 2) → Bool) → Bool × Bool)).filter
        (fun F => joined (s + 2) s F ∧ essential F = Finset.univ)).card =
        Fintype.card (FullTables (s + 2) s) :=
    (Fintype.card_subtype (fun F => joined (s + 2) s F ∧ essential F = Finset.univ)).symm
  have factorCard : Fintype.card (FullTables (s + 2) s) =
      Fintype.card (Σ S : ProperSupports (s + 2), RootsOn S) :=
    Fintype.card_congr (factorMaximal s)
  have sigmaCard : Fintype.card (Σ S : ProperSupports (s + 2), RootsOn S) =
      ∑ S : ProperSupports (s + 2), Fintype.card (RootsOn S) := Fintype.card_sigma
  have groupCard : (∑ S : ProperSupports (s + 2), Fintype.card (RootsOn S)) =
      ∑ S : ProperSupports (s + 2), a (S.val.card - 1) :=
    Finset.sum_congr rfl (fun S _ => cardAt S)
  refine toCard.trans (factorCard.trans (sigmaCard.trans
    (groupCard.trans ((sumProperSupports s a).trans ?_))))
  apply Finset.sum_congr rfl
  intro j _
  change _ * (Fintype.card (RootTables (j + 1)) * Fintype.card (RootTables (s + 1 - j))) = _
  rw [rootCard, rootCard, Nat.mul_assoc]

end PEqualNP.Outside.L_lib_2098_aux


namespace PEqualNP.Outside.L_lib_2098_aux

/-- Full dependence is equivalent to having the complete set of essential addresses. -/
theorem full_iff_essential {n : ℕ} {R : Type*} (eq : DecidableEq (Fin n))
    (F : (Fin n → Bool) → R) :
    (∀ i : Fin n, ∃ x : Fin n → Bool,
      F x ≠ F (@Function.update (Fin n) (fun _ => Bool) eq x i (!(x i)))) ↔
      essential F = Finset.univ := by
  classical
  have same : eq = instDecidableEqFin n := Subsingleton.elim _ _
  rw [same]
  constructor
  · intro h
    apply Finset.eq_univ_of_forall
    intro i
    simpa [essential] using h i
  · intro h i
    have hi : i ∈ essential F := by simp [h]
    simpa [essential] using hi

/-- Full dependence of a single table is preserved when the table is used at both taps. -/
theorem full_diagonal_iff {n : ℕ} (eq : DecidableEq (Fin n)) (f : (Fin n → Bool) → Bool) :
    (∀ i : Fin n, ∃ x : Fin n → Bool,
      diagonal f x ≠ diagonal f (@Function.update (Fin n) (fun _ => Bool) eq x i (!(x i)))) ↔
      essential f = Finset.univ := by
  rw [full_iff_essential, essential_diagonal]

end PEqualNP.Outside.L_lib_2098_aux

open PEqualNP.Outside.L_lib_2098_aux

theorem PEqualNP.Outside.L_lib_2098 : (
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  ∀ s : Nat,
    let joined := fun (n b : Nat) (F : (Fin n → Bool) → Bool × Bool) =>
      ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
        PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+2) C ∧ C.size ≤ b ∧
        ∃ p q : Fin (n+2+C.size), ∀ x : Fin n → Bool,
          let w := C.wires (List.ofFn x ++ [false,true])
          (w.getD p.val false, w.getD q.val false) = F x
    let full := fun (n : Nat) (F : (Fin n → Bool) → Bool × Bool) =>
      ∀ i : Fin n, ∃ x : Fin n → Bool, F x ≠ F (Function.update x i (!(x i)))
    let count := fun (n : Nat) (need : Bool) =>
      ((Finset.univ : Finset ((Fin n → Bool) → Bool × Bool)).filter
        (fun F => joined n s F ∧ (need = true → full n F))).card
    let trees := fun n : Nat =>
      ((Finset.univ : Finset ((Fin n → Bool) → Bool)).filter (fun f =>
        let F := fun x => (f x, f x)
        full n F ∧ joined n (n-1) F)).card
    (∀ t : Nat, count t false =
      (Finset.range (s+3)).sum (fun j => Nat.choose t j * count j true)) ∧
    count (s+2) true = (Finset.range (s+1)).sum (fun j =>
      Nat.choose (s+2) (j+1) * trees (j+1) * trees (s+1-j))
  ) := by
  classical
  dsimp only
  intro s
  let addressEq (n : ℕ) : DecidableEq (Fin n) := fun a b => Classical.propDecidable (a = b)
  constructor
  · intro t
    refine Eq.trans ?_ ((binomial_count t s).trans ?_)
    · apply congrArg Finset.card
      ext F
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.1, fun h => ⟨h, fun impossible => (Bool.false_ne_true impossible).elim⟩⟩
    · apply Finset.sum_congr rfl
      intro j _
      apply congrArg (fun k : ℕ => t.choose j * k)
      apply congrArg Finset.card
      ext F
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_congr_right (fun _ =>
        ⟨fun h _ => (full_iff_essential (addressEq _) F).mpr h,
          fun h => (full_iff_essential (addressEq _) F).mp (h trivial)⟩)
  · refine Eq.trans ?_ ((maximal_count s).trans ?_)
    · apply congrArg Finset.card
      ext F
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_congr_right (fun _ =>
        ⟨fun h => (full_iff_essential (addressEq _) F).mp (h trivial),
          fun h _ => (full_iff_essential (addressEq _) F).mpr h⟩)
    · apply Finset.sum_congr rfl
      intro j _
      apply congrArg₂ (· * ·)
      · apply congrArg (fun k : ℕ => (s + 2).choose (j + 1) * k)
        apply congrArg Finset.card
        ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact and_congr (full_diagonal_iff (addressEq _) f).symm Iff.rfl
      · apply congrArg Finset.card
        ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact and_congr (full_diagonal_iff (addressEq _) f).symm Iff.rfl

