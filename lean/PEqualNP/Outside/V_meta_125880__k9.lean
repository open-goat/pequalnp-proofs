import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_125880__k9.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 6 → Bool) : Bool := (12610095452197551104 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 5 → Bool) : Bool := (808460512 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 4 → Bool) : Bool := (17416 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 3 → Bool) : Bool := (82 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 5 → Bool) : Bool := (4029735136 : ℕ).testBit (tableIndex x)
def f_5 (x : Fin 4 → Bool) : Bool := (50312 : ℕ).testBit (tableIndex x)
def f_6 (x : Fin 3 → Bool) : Bool := (218 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [2, 7]⟩, ⟨.not, [10]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [12, 13]⟩], 14⟩

def okOp (g : Gate) : Bool :=
  match g.op with
  | .and | .or | .not => true
  | _ => false

theorem okOpSound (g : Gate) (ok : okOp g = true) : g.op = .and ∨ g.op = .or ∨ g.op = .not := by
  cases h : g.op <;> simp [okOp, h] at ok ⊢

theorem witnessFit : FanInTwo witness := by
  have legal : witness.gates.all (fun g => okOp g && decide (g.inputs.length ≤ 2)) = true := by
    decide +kernel
  intro g hg
  have passed := List.all_eq_true.mp legal g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at passed
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using okOpSound g passed.1, passed.2⟩

theorem upperHalf : HasCircuitSize 6 f_0 9 :=
  ⟨witness, witnessFit, by decide, by decide +kernel⟩

abbrev WVal := Bool ⊕ ℕ

def evalWVal (w : List Bool) : WVal → Bool
  | .inl b => b
  | .inr idx => w.getD idx false

def extractWires : List WVal → List ℕ
  | [] => []
  | .inr idx :: rest => idx :: extractWires rest
  | .inl _ :: rest => extractWires rest

def hasConst (b : Bool) : List WVal → Bool
  | [] => false
  | .inl c :: rest => (c == b) || hasConst b rest
  | .inr _ :: rest => hasConst b rest

def usedInputs (g : Gate) : List ℕ :=
  match g.op with
  | .not => g.inputs.take 1
  | _ => g.inputs

def stepGate (n : ℕ) (acc : List Gate × List WVal) (g : Gate) : List Gate × List WVal :=
  let gs' := acc.1
  let m := acc.2
  let vs := g.inputs.map (fun u => m.getD u (.inl false))
  match g.op with
  | .not =>
    match vs.headD (.inl false) with
    | .inl b => (gs', m ++ [.inl (!b)])
    | .inr idx => (gs' ++ [⟨.not, [idx]⟩], m ++ [.inr (n + gs'.length)])
  | .and =>
    if hasConst false vs then (gs', m ++ [.inl false])
    else
      match extractWires vs with
      | [] => (gs', m ++ [.inl true])
      | [idx] => (gs', m ++ [.inr idx])
      | ws => (gs' ++ [⟨.and, ws⟩], m ++ [.inr (n + gs'.length)])
  | .or =>
    if hasConst true vs then (gs', m ++ [.inl true])
    else
      match extractWires vs with
      | [] => (gs', m ++ [.inl false])
      | [idx] => (gs', m ++ [.inr idx])
      | ws => (gs' ++ [⟨.or, ws⟩], m ++ [.inr (n + gs'.length)])
  | _ => (gs', m ++ [.inl false])

def initMap (n i : ℕ) (c : Bool) : List WVal :=
  (List.range (n + 1)).map fun k =>
    if k == i then .inl c else if k < i then .inr k else .inr (k - 1)

def insertBit {n : ℕ} (i : Fin (n + 1)) (c : Bool) (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun k =>
    if h1 : k.val = i.val then c
    else if h2 : k.val < i.val then x ⟨k.val, by omega⟩
    else x ⟨k.val - 1, by omega⟩

theorem extractWires_length_le (vs : List WVal) : (extractWires vs).length ≤ vs.length := by
  induction vs with
  | nil => simp [extractWires]
  | cons v rest ih =>
    cases v <;> simp only [extractWires, List.length_cons] <;> omega

theorem extractWires_mem {vs : List WVal} {a : ℕ} (h : a ∈ extractWires vs) :
    .inr a ∈ vs := by
  induction vs with
  | nil => simp [extractWires] at h
  | cons v r ih =>
    cases v with
    | inl _ => simp only [extractWires] at h; exact List.mem_cons_of_mem _ (ih h)
    | inr idx =>
      simp only [extractWires, List.mem_cons] at h
      rcases h with rfl | hr
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hr)

theorem extractWires_length_lt_of_const {vs : List WVal} {b : Bool} (hmem : .inl b ∈ vs) :
    (extractWires vs).length < vs.length := by
  induction vs with
  | nil => simp at hmem
  | cons v r ih =>
    rcases List.mem_cons.1 hmem with rfl | hr
    · simp only [extractWires, List.length_cons]
      have := extractWires_length_le r; omega
    · cases v <;> simp only [extractWires, List.length_cons] <;> have := ih hr <;> omega

theorem hasConst_false_and (w : List Bool) (vs : List WVal) :
    hasConst false vs = true → (vs.map (evalWVal w)).all id = false := by
  induction vs with
  | nil => intro h; simp [hasConst] at h
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | false => intro _; simp [evalWVal]
      | true =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.all_cons, evalWVal, id_eq, Bool.true_and]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.all_cons, id_eq, ih h, Bool.and_false]

theorem extractWires_and (w : List Bool) (vs : List WVal) :
    hasConst false vs = false →
    (vs.map (evalWVal w)).all id = ((extractWires vs).map fun idx => w.getD idx false).all id := by
  induction vs with
  | nil => intro _; rfl
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | false => intro h; simp [hasConst] at h
      | true =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.all_cons, evalWVal, id_eq, Bool.true_and, extractWires]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.all_cons, evalWVal, id_eq, extractWires, ih h]

theorem hasConst_true_or (w : List Bool) (vs : List WVal) :
    hasConst true vs = true → (vs.map (evalWVal w)).any id = true := by
  induction vs with
  | nil => intro h; simp [hasConst] at h
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | true => intro _; simp [evalWVal]
      | false =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.any_cons, evalWVal, id_eq, Bool.false_or]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.any_cons, id_eq, ih h, Bool.or_true]

theorem extractWires_or (w : List Bool) (vs : List WVal) :
    hasConst true vs = false →
    (vs.map (evalWVal w)).any id = ((extractWires vs).map fun idx => w.getD idx false).any id := by
  induction vs with
  | nil => intro _; rfl
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | true => intro h; simp [hasConst] at h
      | false =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.any_cons, evalWVal, id_eq, Bool.false_or, extractWires]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.any_cons, evalWVal, id_eq, extractWires, ih h]

theorem list_getD_append_right {α : Type} (l : List α) (a d : α) (k : ℕ) :
    (l ++ [a]).getD k d = if k < l.length then l.getD k d else if k = l.length then a else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split_ifs with h1 h2
  · rfl
  · subst h2; simp
  · have hge : 1 ≤ k - l.length := by omega
    rw [List.getElem?_eq_none (by simp; omega)]
    rfl

theorem getD_of_lt_append {α : Type} (l : List α) (a d : α) (k : ℕ) (hk : k < l.length) :
    (l ++ [a]).getD k d = l.getD k d := by
  rw [list_getD_append_right]
  simp [hk]

theorem evalWVal_append (w : List Bool) (b : Bool) (v : WVal)
    (h : match v with | .inl _ => True | .inr idx => idx < w.length) :
    evalWVal (w ++ [b]) v = evalWVal w v := by
  cases v with
  | inl c => rfl
  | inr idx => exact getD_of_lt_append w b false idx h

def ValidMap (bound : ℕ) (m : List WVal) : Prop :=
  ∀ v ∈ m, match v with | .inl _ => True | .inr idx => idx < bound

def ValidGateOp (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

def SimInv (n : ℕ) (x : List Bool) (w : List Bool) (gs' : List Gate) (m : List WVal) : Prop :=
  (∀ g' ∈ gs', ValidGateOp g') ∧
  w.length = m.length ∧
  ValidMap (n + gs'.length) m ∧
  (∀ k, w.getD k false = evalWVal (Circuit.wires ⟨gs', 0⟩ x) (m.getD k (.inl false)))

theorem wires_length (gs : List Gate) (x : List Bool) :
    (Circuit.wires ⟨gs, 0⟩ x).length = x.length + gs.length := by
  unfold Circuit.wires
  dsimp
  induction gs using List.reverseRecOn with
  | nil => simp
  | append_singleton gs g ih =>
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton, ih]
    omega

theorem wires_append_singleton (gs : List Gate) (g : Gate) (x : List Bool) :
    Circuit.wires ⟨gs ++ [g], 0⟩ x =
      let w := Circuit.wires ⟨gs, 0⟩ x
      w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)] := by
  unfold Circuit.wires
  simp [List.foldl_append]

theorem validMap_mono {b1 b2 : ℕ} {m : List WVal} (hle : b1 ≤ b2) (h : ValidMap b1 m) : ValidMap b2 m := by
  intro v hv
  have := h v hv
  cases v with
  | inl _ => trivial
  | inr idx => omega

theorem getD_mem_or_const (m : List WVal) (k : ℕ) :
    m.getD k (.inl false) ∈ m ∨ m.getD k (.inl false) = .inl false := by
  by_cases hk : k < m.length
  · left
    rw [List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem hk
  · right
    rw [List.getD_eq_default _ _ (by omega)]

theorem evalWVal_map_inputs (w w' : List Bool) (m : List WVal) (ins : List ℕ)
    (heq : ∀ k, w.getD k false = evalWVal w' (m.getD k (.inl false))) :
    ins.map (fun u => w.getD u false) = (ins.map fun u => m.getD u (.inl false)).map (evalWVal w') := by
  rw [List.map_map]
  apply List.map_congr_left
  intro u _
  exact heq u

theorem stepGate_len_le (n : ℕ) (acc : List Gate × List WVal) (g : Gate) :
    (stepGate n acc g).1.length ≤ acc.1.length + 1 := by
  unfold stepGate
  cases g.op <;> dsimp
  · split_ifs
    · simp
    · cases extractWires _ with
      | nil => simp
      | cons a tl => cases tl <;> simp
  · split_ifs
    · simp
    · cases extractWires _ with
      | nil => simp
      | cons a tl => cases tl <;> simp
  · cases List.headD _ _ <;> simp
  · simp
  · simp

theorem foldl_stepGate_len_le (n : ℕ) (gs : List Gate) (acc : List Gate × List WVal) :
    (gs.foldl (stepGate n) acc).1.length ≤ acc.1.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp
  | cons g r ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := stepGate_len_le n acc g
    have h2 := ih (stepGate n acc g)
    omega

theorem stepGate_simInv (n : ℕ) (x : List Bool) (hx : x.length = n)
    (w : List Bool) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (hinv : SimInv n x w gs' m) :
    let res := stepGate n (gs', m) g
    SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) res.1 res.2 := by
  rcases hinv with ⟨hfan, hwlen, hvm, heq⟩
  set w' := Circuit.wires ⟨gs', 0⟩ x
  have hw'len : w'.length = n + gs'.length := by rw [wires_length, hx]
  set vs := g.inputs.map (fun u => m.getD u (.inl false))
  have hmap : g.inputs.map (fun u => w.getD u false) = vs.map (evalWVal w') :=
    evalWVal_map_inputs w w' m g.inputs heq
  have hvm_vs : ∀ v ∈ vs, match v with | .inl _ => True | .inr idx => idx < n + gs'.length := by
    intro v hv
    rcases List.mem_map.1 hv with ⟨u, _, rfl⟩
    rcases getD_mem_or_const m u with hm | hc
    · exact hvm _ hm
    · rw [hc]; trivial
  have hsame : ∀ (vnew : WVal),
      (match vnew with | .inl _ => True | .inr idx => idx < n + gs'.length) →
      (evalWVal w' vnew = g.op.eval (g.inputs.map fun u => w.getD u false)) →
      SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) gs' (m ++ [vnew]) := by
    intro vnew hvnew heval
    refine ⟨hfan, by simp [hwlen], ?_, ?_⟩
    · intro v hv
      rcases List.mem_append.1 hv with hm | hs
      · exact hvm v hm
      · rw [List.mem_singleton.1 hs]; exact hvnew
    · intro k
      rw [list_getD_append_right, list_getD_append_right, hwlen]
      split_ifs with h1 h2
      · exact heq k
      · exact heval.symm
      · rfl
  have hemit : ∀ (gnew : Gate),
      ValidGateOp gnew →
      (gnew.op.eval (gnew.inputs.map fun u => w'.getD u false) = g.op.eval (g.inputs.map fun u => w.getD u false)) →
      SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)])
        (gs' ++ [gnew]) (m ++ [.inr (n + gs'.length)]) := by
    intro gnew hgnew heval
    refine ⟨?_, by simp [hwlen], ?_, ?_⟩
    · intro g0 hg0
      rcases List.mem_append.1 hg0 with h0 | h0
      · exact hfan g0 h0
      · rw [List.mem_singleton.1 h0]; exact hgnew
    · intro v hv
      rcases List.mem_append.1 hv with hm | hs
      · exact validMap_mono (by simp) hvm v hm
      · rw [List.mem_singleton.1 hs]; simp
    · intro k
      rw [wires_append_singleton, list_getD_append_right, list_getD_append_right, hwlen]
      split_ifs with h1 h2
      · rw [heq k]
        have hvk : match m.getD k (.inl false) with | .inl _ => True | .inr idx => idx < w'.length := by
          rw [hw'len]
          rcases getD_mem_or_const m k with hm | hc
          · exact hvm _ hm
          · rw [hc]; trivial
        exact (evalWVal_append w' _ _ hvk).symm
      · simp only [evalWVal]
        rw [list_getD_append_right, hw'len]
        have hnot : ¬ (n + gs'.length < n + gs'.length) := by omega
        simp only [hnot, ite_false, ite_true]
        exact heval.symm
      · rfl
  rcases hg with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · simp only [stepGate, hop]
    split_ifs with hcf
    · simpa [hop] using hsame (.inl false) trivial (by rw [hop, GateOp.eval, hmap]; exact (hasConst_false_and w' vs hcf).symm)
    · have hcf' : hasConst false vs = false := Bool.eq_false_iff.2 hcf
      have hev := extractWires_and w' vs hcf'
      have hwl : (extractWires vs).length ≤ 2 := by
        have := extractWires_length_le vs
        have : vs.length = g.inputs.length := List.length_map ..
        omega
      cases hws : extractWires vs with
      | nil =>
        simpa [hop] using hsame (.inl true) trivial (by rw [hop, GateOp.eval, hmap, hev, hws]; rfl)
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : .inr a ∈ vs := extractWires_mem (by rw [hws]; exact List.mem_cons_self)
          have hal : a < n + gs'.length := hvm_vs (.inr a) ha
          simpa [hop] using hsame (.inr a) hal (by rw [hop, GateOp.eval, hmap, hev, hws]; simp [evalWVal])
        | cons b tl2 =>
          simpa [hop] using hemit ⟨.and, a :: b :: tl2⟩ ⟨by simp, by rw [← hws]; exact hwl⟩
            (by rw [hop, GateOp.eval, GateOp.eval, hmap, hev, hws])
  · simp only [stepGate, hop]
    split_ifs with hct
    · simpa [hop] using hsame (.inl true) trivial (by rw [hop, GateOp.eval, hmap]; exact (hasConst_true_or w' vs hct).symm)
    · have hct' : hasConst true vs = false := Bool.eq_false_iff.2 hct
      have hev := extractWires_or w' vs hct'
      have hwl : (extractWires vs).length ≤ 2 := by
        have := extractWires_length_le vs
        have : vs.length = g.inputs.length := List.length_map ..
        omega
      cases hws : extractWires vs with
      | nil =>
        simpa [hop] using hsame (.inl false) trivial (by rw [hop, GateOp.eval, hmap, hev, hws]; rfl)
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : .inr a ∈ vs := extractWires_mem (by rw [hws]; exact List.mem_cons_self)
          have hal : a < n + gs'.length := hvm_vs (.inr a) ha
          simpa [hop] using hsame (.inr a) hal (by rw [hop, GateOp.eval, hmap, hev, hws]; simp [evalWVal])
        | cons b tl2 =>
          simpa [hop] using hemit ⟨.or, a :: b :: tl2⟩ ⟨by simp, by rw [← hws]; exact hwl⟩
            (by rw [hop, GateOp.eval, GateOp.eval, hmap, hev, hws])
  · simp only [stepGate, hop]
    cases hv : vs.headD (.inl false) with
    | inl b =>
      simpa [hop] using hsame (.inl (!b)) trivial (by
        rw [hop, GateOp.eval, hmap]
        cases hvs : vs with
        | nil => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl
        | cons v r => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl)
    | inr idx =>
      simpa [hop] using hemit ⟨.not, [idx]⟩ ⟨by simp, by simp⟩ (by
        rw [hop, GateOp.eval, GateOp.eval, hmap]
        cases hvs : vs with
        | nil => rw [hvs] at hv; simp [List.headD] at hv
        | cons v r => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl)

theorem stepGate_map_append (n : ℕ) (acc : List Gate × List WVal) (g : Gate) :
    ∃ v, (stepGate n acc g).2 = acc.2 ++ [v] := by
  unfold stepGate
  cases g.op <;> dsimp
  · split_ifs
    · exact ⟨_, rfl⟩
    · cases extractWires _ with
      | nil => exact ⟨_, rfl⟩
      | cons a tl => cases tl <;> exact ⟨_, rfl⟩
  · split_ifs
    · exact ⟨_, rfl⟩
    · cases extractWires _ with
      | nil => exact ⟨_, rfl⟩
      | cons a tl => cases tl <;> exact ⟨_, rfl⟩
  · cases List.headD _ _ <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem stepGate_drops_of_const_in (n : ℕ) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (u : ℕ) (hu : u ∈ usedInputs g) (b : Bool) (hm : m.getD u (.inl false) = .inl b) :
    (stepGate n (gs', m) g).1.length = gs'.length := by
  rcases hg with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · simp only [usedInputs, hop] at hu
    have hmem : .inl b ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hlt := extractWires_length_lt_of_const hmem
    have hle1 : (extractWires (g.inputs.map fun v => m.getD v (.inl false))).length ≤ 1 := by
      have : (g.inputs.map fun v => m.getD v (.inl false)).length = g.inputs.length := List.length_map ..
      omega
    simp only [stepGate, hop]
    split_ifs
    · rfl
    · cases hws : extractWires (g.inputs.map fun v => m.getD v (.inl false)) with
      | nil => rfl
      | cons a tl =>
        cases tl with
        | nil => rfl
        | cons b2 tl2 => rw [hws] at hle1; simp at hle1
  · simp only [usedInputs, hop] at hu
    have hmem : .inl b ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hlt := extractWires_length_lt_of_const hmem
    have hle1 : (extractWires (g.inputs.map fun v => m.getD v (.inl false))).length ≤ 1 := by
      have : (g.inputs.map fun v => m.getD v (.inl false)).length = g.inputs.length := List.length_map ..
      omega
    simp only [stepGate, hop]
    split_ifs
    · rfl
    · cases hws : extractWires (g.inputs.map fun v => m.getD v (.inl false)) with
      | nil => rfl
      | cons a tl =>
        cases tl with
        | nil => rfl
        | cons b2 tl2 => rw [hws] at hle1; simp at hle1
  · simp only [usedInputs, hop] at hu
    cases hgi : g.inputs with
    | nil => rw [hgi] at hu; simp at hu
    | cons a tl =>
      rw [hgi] at hu
      simp only [List.take, List.mem_singleton] at hu
      subst hu
      simp only [stepGate, hop, hgi, List.map_cons, List.headD_cons, hm]

theorem foldl_stepGate_inv (n : ℕ) (x : List Bool) (hx : x.length = n)
    (gs : List Gate) (hgs : ∀ g ∈ gs, ValidGateOp g)
    (w : List Bool) (gs' : List Gate) (m : List WVal)
    (hinv : SimInv n x w gs' m) :
    let res := gs.foldl (stepGate n) (gs', m)
    let wf := gs.foldl (fun w0 g => w0 ++ [g.op.eval (g.inputs.map fun u => w0.getD u false)]) w
    SimInv n x wf res.1 res.2 := by
  induction gs generalizing w gs' m with
  | nil => exact hinv
  | cons g rest ih =>
    have hg : ValidGateOp g := hgs g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, ValidGateOp g0 := fun g0 h0 => hgs g0 (List.mem_cons_of_mem _ h0)
    have h1 := stepGate_simInv n x hx w gs' m g hg hinv
    exact ih hrest _ (stepGate n (gs', m) g).1 (stepGate n (gs', m) g).2 h1

theorem foldl_stepGate_drops (n : ℕ) (gs : List Gate) (hgs : ∀ g ∈ gs, ValidGateOp g)
    (u : ℕ) (b : Bool) (gs' : List Gate) (m : List WVal)
    (hu : u < m.length) (hm : m.getD u (.inl false) = .inl b)
    (hused : ∃ g ∈ gs, u ∈ usedInputs g) :
    (gs.foldl (stepGate n) (gs', m)).1.length + 1 ≤ gs'.length + gs.length := by
  induction gs generalizing gs' m with
  | nil => rcases hused with ⟨g, hg, _⟩; simp at hg
  | cons g rest ih =>
    have hg : ValidGateOp g := hgs g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, ValidGateOp g0 := fun g0 h0 => hgs g0 (List.mem_cons_of_mem _ h0)
    obtain ⟨vnew, hvnew⟩ := stepGate_map_append n (gs', m) g
    have hstep_le : (stepGate n (gs', m) g).1.length ≤ gs'.length + 1 := stepGate_len_le n (gs', m) g
    rcases hused with ⟨g0, hg0, hu0⟩
    rcases List.mem_cons.1 hg0 with rfl | hmem
    · have hdrop := stepGate_drops_of_const_in n gs' m g0 hg u hu0 b hm
      have h2 := foldl_stepGate_len_le n rest (stepGate n (gs', m) g0)
      simp only [List.foldl_cons, List.length_cons]
      omega
    · have hu' : u < (stepGate n (gs', m) g).2.length := by rw [hvnew]; simp; omega
      have hm' : (stepGate n (gs', m) g).2.getD u (.inl false) = .inl b := by
        rw [hvnew, getD_of_lt_append _ _ _ u hu, hm]
      have h2 := ih hrest (stepGate n (gs', m) g).1 (stepGate n (gs', m) g).2 hu' hm' ⟨g0, hmem, hu0⟩
      simp only [Prod.mk.eta] at h2
      simp only [List.foldl_cons, List.length_cons]
      omega

theorem wires_eq_of_unused (i : ℕ) (gs : List Gate)
    (hunused : ∀ g ∈ gs, i ∉ usedInputs g)
    (w1 w2 : List Bool) (hlen : w1.length = w2.length) (hi : i < w1.length)
    (heq : ∀ k, k ≠ i → w1.getD k false = w2.getD k false) :
    let f1 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w1
    let f2 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w2
    ∀ k, k ≠ i → f1.getD k false = f2.getD k false := by
  induction gs generalizing w1 w2 with
  | nil => exact heq
  | cons g rest ih =>
    have hgi : i ∉ usedInputs g := hunused g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, i ∉ usedInputs g0 := fun g0 h0 => hunused g0 (List.mem_cons_of_mem _ h0)
    have hgeval : g.op.eval (g.inputs.map fun u => w1.getD u false) =
                  g.op.eval (g.inputs.map fun u => w2.getD u false) := by
      cases hop : g.op with
      | not =>
        simp only [usedInputs, hop] at hgi
        cases hgin : g.inputs with
        | nil => rfl
        | cons a tl =>
          rw [hgin] at hgi
          simp only [List.take, List.mem_singleton] at hgi
          simp only [GateOp.eval, List.map_cons, List.headD_cons, heq a (Ne.symm hgi)]
      | and =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | or =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | mod m =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | maj =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
    apply ih hrest
    · simp [hlen]
    · simp; omega
    · intro k hk
      rw [list_getD_append_right, list_getD_append_right, hlen, hgeval]
      split_ifs with h1 h2
      · exact heq k hk
      · rfl
      · rfl

theorem initMap_simInv (n : ℕ) (i : Fin (n + 1)) (c : Bool) (x : Fin n → Bool) :
    SimInv n (List.ofFn x) (List.ofFn (insertBit i c x)) [] (initMap n i.val c) := by
  refine ⟨by simp, by simp [initMap], ?_, ?_⟩
  · intro v hv
    rcases List.mem_map.1 hv with ⟨k, hk, rfl⟩
    have hkl : k < n + 1 := List.mem_range.1 hk
    dsimp
    split_ifs with h1 h2
    · trivial
    · simp; omega
    · simp at h1; simp; omega
  · intro k
    have hlen_x : (List.ofFn (insertBit i c x)).length = n + 1 := List.length_ofFn
    have hlen_m : (initMap n i.val c).length = n + 1 := by simp [initMap]
    by_cases hk : k < n + 1
    · rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      simp only [List.getElem_ofFn, initMap, List.getElem_map, List.getElem_range, insertBit]
      by_cases h1 : k = i.val
      · simp [h1, evalWVal]
      · by_cases h2 : k < i.val
        · simp only [h1, h2, dite_false, dite_true, beq_iff_eq, ite_false, ite_true, evalWVal, Circuit.wires, List.foldl_nil]
          rw [List.getD_eq_getElem _ _ (by simp; omega)]
          simp
        · simp only [h1, h2, dite_false, beq_iff_eq, ite_false, evalWVal, Circuit.wires, List.foldl_nil]
          rw [List.getD_eq_getElem _ _ (by simp; omega)]
          simp
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      rfl

theorem size_ge_add_one_of_restrict {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool)
    (i : Fin (n + 1)) (c : Bool)
    (hdep : ∃ x : Fin n → Bool, f (insertBit i false x) ≠ f (insertBit i true x))
    (hnc : ∃ x1 x2 : Fin n → Bool, f (insertBit i c x1) ≠ f (insertBit i c x2))
    (lb : ℕ)
    (hsub : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i c x)) t' → lb ≤ t') :
    ∀ t : ℕ, HasCircuitSize (n + 1) f t → lb + 1 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hgs : ∀ g ∈ C.gates, ValidGateOp g := hfan
  set res := C.gates.foldl (stepGate n) ([], initMap n i.val c) with hres_def
  have hsim : ∀ x : Fin n → Bool,
      SimInv n (List.ofFn x) (C.wires (List.ofFn (insertBit i c x))) res.1 res.2 := by
    intro x
    have h := foldl_stepGate_inv n (List.ofFn x) List.length_ofFn C.gates hgs
      (List.ofFn (insertBit i c x)) [] (initMap n i.val c) (initMap_simInv n i c x)
    simpa [Circuit.wires, hres_def] using h
  cases hout : res.2.getD C.output (.inl false) with
  | inl b =>
    rcases hnc with ⟨x1, x2, hne⟩
    have h1 : f (insertBit i c x1) = b := by
      rw [← hev (insertBit i c x1), Circuit.eval, (hsim x1).2.2.2 C.output, hout]; rfl
    have h2 : f (insertBit i c x2) = b := by
      rw [← hev (insertBit i c x2), Circuit.eval, (hsim x2).2.2.2 C.output, hout]; rfl
    exact absurd (h1.trans h2.symm) hne
  | inr out' =>
    have hused : ∃ g ∈ C.gates, i.val ∈ usedInputs g := by
      by_contra hno
      push Not at hno
      have hout_ne : C.output ≠ i.val := by
        intro heq_out
        have hmi : (initMap n i.val c).getD i.val (.inl false) = .inl c := by
          rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]
          simp [initMap]
        have hpres : ∀ (l : List Gate) (a : List Gate × List WVal),
            i.val < a.2.length → a.2.getD i.val (.inl false) = .inl c →
            (l.foldl (stepGate n) a).2.getD i.val (.inl false) = .inl c := by
          intro l
          induction l with
          | nil => intro a _ h; exact h
          | cons g r ih =>
            intro a hlt hm
            obtain ⟨v, hv⟩ := stepGate_map_append n a g
            apply ih
            · rw [hv]; simp; omega
            · rw [hv, getD_of_lt_append _ _ _ i.val hlt, hm]
        have hfin : res.2.getD i.val (.inl false) = .inl c :=
          hpres C.gates ([], initMap n i.val c) (by simp [initMap]; omega) hmi
        rw [← heq_out] at hfin
        rw [hfin] at hout
        cases hout
      rcases hdep with ⟨x0, hne⟩
      have h01 := wires_eq_of_unused i.val C.gates hno
        (List.ofFn (insertBit i false x0)) (List.ofFn (insertBit i true x0))
        (by simp) (by simp; omega) (by
          intro k hk
          by_cases hkn : k < n + 1
          · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
            simp only [List.getElem_ofFn, insertBit, hk, dite_false]
          · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)])
      have hsame_ev : C.eval (List.ofFn (insertBit i false x0)) = C.eval (List.ofFn (insertBit i true x0)) :=
        h01 C.output hout_ne
      rw [hev, hev] at hsame_ev
      exact hne hsame_ev
    have hmi : (initMap n i.val c).getD i.val (.inl false) = .inl c := by
      rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]
      simp [initMap]
    have hdrop : res.1.length + 1 ≤ C.gates.length := by
      have h := foldl_stepGate_drops n C.gates hgs i.val c [] (initMap n i.val c)
        (by simp [initMap]; omega) hmi hused
      simpa [hres_def] using h
    have hC' : HasCircuitSize n (fun x => f (insertBit i c x)) res.1.length := by
      refine ⟨⟨res.1, out'⟩, (hsim (fun _ => false)).1, le_refl _, ?_⟩
      intro x
      dsimp only
      rw [← hev (insertBit i c x)]
      unfold Circuit.eval
      rw [(hsim x).2.2.2 C.output, hout]
      rfl
    have hlb := hsub res.1.length hC'
    have hsz' : C.gates.length ≤ t := hsz
    omega



theorem hasConst_of_mem {b : Bool} {vs : List WVal} (h : .inl b ∈ vs) : hasConst b vs = true := by
  induction vs with
  | nil => simp at h
  | cons v r ih =>
    rcases List.mem_cons.1 h with rfl | hr
    · simp [hasConst]
    · cases v <;> simp [hasConst, ih hr]

theorem foldl_stepGate_map_len (n : ℕ) (gs : List Gate) (a : List Gate × List WVal) :
    (gs.foldl (stepGate n) a).2.length = a.2.length + gs.length := by
  induction gs generalizing a with
  | nil => simp
  | cons g r ih =>
    obtain ⟨v, hv⟩ := stepGate_map_append n a g
    rw [List.foldl_cons, ih, hv, List.length_append, List.length_singleton, List.length_cons]
    omega

theorem foldl_stepGate_preserves_const (n : ℕ) (gs : List Gate) (a : List Gate × List WVal)
    (u : ℕ) (b : Bool) (hlt : u < a.2.length) (hm : a.2.getD u (.inl false) = .inl b) :
    (gs.foldl (stepGate n) a).2.getD u (.inl false) = .inl b := by
  induction gs generalizing a with
  | nil => exact hm
  | cons g r ih =>
    obtain ⟨v, hv⟩ := stepGate_map_append n a g
    apply ih
    · rw [hv]; simp; omega
    · rw [hv, getD_of_lt_append _ _ _ u hlt, hm]

theorem stepGate_const_out (n : ℕ) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (u : ℕ) (hu : u ∈ usedInputs g) (c : Bool)
    (hm : m.getD u (.inl false) = .inl c)
    (hc : (g.op = .and → c = false) ∧ (g.op = .or → c = true)) :
    ∃ b1 : Bool, (stepGate n (gs', m) g).1 = gs' ∧ (stepGate n (gs', m) g).2 = m ++ [.inl b1] := by
  rcases hg with ⟨hop, _⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · have hcf : c = false := hc.1 hop
    subst hcf
    simp only [usedInputs, hop] at hu
    have hmem : .inl false ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hhc : hasConst false (g.inputs.map fun v => m.getD v (.inl false)) = true :=
      hasConst_of_mem hmem
    exact ⟨false, by simp only [stepGate, hop, hhc, ↓reduceIte], by simp only [stepGate, hop, hhc, ↓reduceIte]⟩
  · have hct : c = true := hc.2 hop
    subst hct
    simp only [usedInputs, hop] at hu
    have hmem : .inl true ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hhc : hasConst true (g.inputs.map fun v => m.getD v (.inl false)) = true :=
      hasConst_of_mem hmem
    exact ⟨true, by simp only [stepGate, hop, hhc, ↓reduceIte], by simp only [stepGate, hop, hhc, ↓reduceIte]⟩
  · simp only [usedInputs, hop] at hu
    cases hgi : g.inputs with
    | nil => rw [hgi] at hu; simp at hu
    | cons a tl =>
      rw [hgi] at hu
      simp only [List.take, List.mem_singleton] at hu
      subst hu
      exact ⟨!c, by simp only [stepGate, hop, hgi, List.map_cons, List.headD_cons, hm], by simp only [stepGate, hop, hgi, List.map_cons, List.headD_cons, hm]⟩

theorem list_split_first_used (u : ℕ) (gs : List Gate) (h : ∃ g ∈ gs, u ∈ usedInputs g) :
    ∃ pre g post, gs = pre ++ g :: post ∧ (∀ g0 ∈ pre, u ∉ usedInputs g0) ∧ u ∈ usedInputs g := by
  induction gs with
  | nil => rcases h with ⟨g, hg, _⟩; simp at hg
  | cons g rest ih =>
    by_cases hgu : u ∈ usedInputs g
    · exact ⟨[], g, rest, rfl, by simp, hgu⟩
    · have hrest : ∃ g0 ∈ rest, u ∈ usedInputs g0 := by
        rcases h with ⟨g0, hg0, hu0⟩
        rcases List.mem_cons.1 hg0 with rfl | hr
        · exact absurd hu0 hgu
        · exact ⟨g0, hr, hu0⟩
      obtain ⟨pre, g1, post, hsplit, hpre, hg1⟩ := ih hrest
      refine ⟨g :: pre, g1, post, by simp [hsplit], ?_, hg1⟩
      intro g0 hg0
      rcases List.mem_cons.1 hg0 with rfl | hr
      · exact hgu
      · exact hpre g0 hr

theorem wires_eq_of_unused2 (u1 u2 : ℕ) (gs : List Gate)
    (hunused : ∀ g ∈ gs, u1 ∉ usedInputs g ∧ u2 ∉ usedInputs g)
    (w1 w2 : List Bool) (hlen : w1.length = w2.length)
    (heq : ∀ k, k ≠ u1 → k ≠ u2 → w1.getD k false = w2.getD k false) :
    let f1 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w1
    let f2 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w2
    ∀ k, k ≠ u1 → k ≠ u2 → f1.getD k false = f2.getD k false := by
  induction gs generalizing w1 w2 with
  | nil => exact heq
  | cons g rest ih =>
    have hgi := hunused g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, u1 ∉ usedInputs g0 ∧ u2 ∉ usedInputs g0 :=
      fun g0 h0 => hunused g0 (List.mem_cons_of_mem _ h0)
    have hgeval : g.op.eval (g.inputs.map fun u => w1.getD u false) =
                  g.op.eval (g.inputs.map fun u => w2.getD u false) := by
      cases hop : g.op with
      | not =>
        simp only [usedInputs, hop] at hgi
        cases hgin : g.inputs with
        | nil => rfl
        | cons a tl =>
          rw [hgin] at hgi
          simp only [List.take, List.mem_singleton] at hgi
          simp only [GateOp.eval, List.map_cons, List.headD_cons, heq a (Ne.symm hgi.1) (Ne.symm hgi.2)]
      | and =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi.1 (h ▸ hu)) (fun h => hgi.2 (h ▸ hu))
      | or =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi.1 (h ▸ hu)) (fun h => hgi.2 (h ▸ hu))
      | mod m =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi.1 (h ▸ hu)) (fun h => hgi.2 (h ▸ hu))
      | maj =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi.1 (h ▸ hu)) (fun h => hgi.2 (h ▸ hu))
    apply ih hrest
    · simp [hlen]
    · intro k hk1 hk2
      rw [list_getD_append_right, list_getD_append_right, hlen, hgeval]
      split_ifs with h1 h2
      · exact heq k hk1 hk2
      · rfl
      · rfl

theorem size_ge_add_two_of_restrict {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool)
    (i : Fin (n + 1))
    (hdep : ∃ x : Fin n → Bool, f (insertBit i false x) ≠ f (insertBit i true x))
    (hnc0 : ∃ x1 x2 : Fin n → Bool, f (insertBit i false x1) ≠ f (insertBit i false x2))
    (hnc1 : ∃ x1 x2 : Fin n → Bool, f (insertBit i true x1) ≠ f (insertBit i true x2))
    (lb : ℕ)
    (hsub0 : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i false x)) t' → lb ≤ t')
    (hsub1 : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i true x)) t' → lb ≤ t') :
    ∀ t : ℕ, HasCircuitSize (n + 1) f t → lb + 2 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hgs : ∀ g ∈ C.gates, ValidGateOp g := hfan
  have hused : ∃ g ∈ C.gates, i.val ∈ usedInputs g := by
    by_contra hno
    push Not at hno
    have hout_ne : C.output ≠ i.val := by
      intro heq_out
      rcases hnc0 with ⟨x1, x2, hne⟩
      have hsim0 := foldl_stepGate_inv n (List.ofFn x1) List.length_ofFn C.gates hgs
        (List.ofFn (insertBit i false x1)) [] (initMap n i.val false) (initMap_simInv n i false x1)
      have hsim1 := foldl_stepGate_inv n (List.ofFn x2) List.length_ofFn C.gates hgs
        (List.ofFn (insertBit i false x2)) [] (initMap n i.val false) (initMap_simInv n i false x2)
      have hmi : (initMap n i.val false).getD i.val (.inl false) = .inl false := by
        rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]; simp [initMap]
      have hfin := foldl_stepGate_preserves_const n C.gates ([], initMap n i.val false) i.val false (by simp [initMap]; omega) hmi
      have h1 : f (insertBit i false x1) = false := by
        rw [← hev (insertBit i false x1)]; unfold Circuit.eval Circuit.wires
        rw [hsim0.2.2.2 C.output, heq_out, hfin]; rfl
      have h2 : f (insertBit i false x2) = false := by
        rw [← hev (insertBit i false x2)]; unfold Circuit.eval Circuit.wires
        rw [hsim1.2.2.2 C.output, heq_out, hfin]; rfl
      exact hne (h1.trans h2.symm)
    rcases hdep with ⟨x0, hne⟩
    have h01 := wires_eq_of_unused i.val C.gates hno
      (List.ofFn (insertBit i false x0)) (List.ofFn (insertBit i true x0))
      (by simp) (by simp; omega) (by
        intro k hk
        by_cases hkn : k < n + 1
        · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
          simp only [List.getElem_ofFn, insertBit, hk, dite_false]
        · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)])
    have hsame_ev : C.eval (List.ofFn (insertBit i false x0)) = C.eval (List.ofFn (insertBit i true x0)) :=
      h01 C.output hout_ne
    rw [hev, hev] at hsame_ev
    exact hne hsame_ev
  obtain ⟨pre, g1, post, hsplit, hpre_un, hg1_u⟩ := list_split_first_used i.val C.gates hused
  let c : Bool := match g1.op with | .or => true | _ => false
  have hc_cond : (g1.op = .and → c = false) ∧ (g1.op = .or → c = true) := by
    cases hop : g1.op <;> simp [c, hop]
  have hnc_c : ∃ x1 x2 : Fin n → Bool, f (insertBit i c x1) ≠ f (insertBit i c x2) := by
    cases c with
    | false => exact hnc0
    | true => exact hnc1
  have hsub_c : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i c x)) t' → lb ≤ t' := by
    cases c with
    | false => exact hsub0
    | true => exact hsub1
  set acc0 := pre.foldl (stepGate n) ([], initMap n i.val c) with hacc0_def
  set acc1 := stepGate n acc0 g1 with hacc1_def
  set res := post.foldl (stepGate n) acc1 with hres_def
  have hres_eq : C.gates.foldl (stepGate n) ([], initMap n i.val c) = res := by
    rw [hsplit, List.foldl_append, List.foldl_cons]
  have hsim : ∀ x : Fin n → Bool,
      SimInv n (List.ofFn x) (C.wires (List.ofFn (insertBit i c x))) res.1 res.2 := by
    intro x
    have h := foldl_stepGate_inv n (List.ofFn x) List.length_ofFn C.gates hgs
      (List.ofFn (insertBit i c x)) [] (initMap n i.val c) (initMap_simInv n i c x)
    simpa [Circuit.wires, hres_eq] using h
  have hmi : (initMap n i.val c).getD i.val (.inl false) = .inl c := by
    rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]; simp [initMap]
  have hacc0_len : acc0.2.length = n + 1 + pre.length := by
    rw [hacc0_def, foldl_stepGate_map_len]; simp [initMap]
  have hacc0_i : acc0.2.getD i.val (.inl false) = .inl c :=
    foldl_stepGate_preserves_const n pre ([], initMap n i.val c) i.val c (by simp [initMap]; omega) hmi
  have hg1_v : ValidGateOp g1 := hgs g1 (by rw [hsplit]; simp)
  have hpost_v : ∀ g ∈ post, ValidGateOp g := fun g hg => hgs g (by rw [hsplit]; simp [hg])
  obtain ⟨b1, hacc1_g, hacc1_m⟩ := stepGate_const_out n acc0.1 acc0.2 g1 hg1_v i.val hg1_u c hacc0_i hc_cond
  have hacc1_len : acc1.2.length = n + 1 + pre.length + 1 := by
    rw [hacc1_def, hacc1_m, List.length_append, List.length_singleton, hacc0_len]
  have hacc1_i : acc1.2.getD i.val (.inl false) = .inl c := by
    rw [hacc1_def, hacc1_m, getD_of_lt_append _ _ _ i.val (by omega), hacc0_i]
  set w1 : ℕ := n + 1 + pre.length
  have hacc1_w1 : acc1.2.getD w1 (.inl false) = .inl b1 := by
    rw [hacc1_def, hacc1_m, list_getD_append_right]
    simp [hacc0_len, w1]
  cases hout : res.2.getD C.output (.inl false) with
  | inl b =>
    rcases hnc_c with ⟨x1, x2, hne⟩
    have h1 : f (insertBit i c x1) = b := by
      rw [← hev (insertBit i c x1), Circuit.eval, (hsim x1).2.2.2 C.output, hout]; rfl
    have h2 : f (insertBit i c x2) = b := by
      rw [← hev (insertBit i c x2), Circuit.eval, (hsim x2).2.2.2 C.output, hout]; rfl
    exact absurd (h1.trans h2.symm) hne
  | inr out' =>
    have hout_ne_i : C.output ≠ i.val := by
      intro heq_o
      have hfin := foldl_stepGate_preserves_const n post acc1 i.val c (by omega) hacc1_i
      rw [← hres_def, ← heq_o] at hfin; rw [hfin] at hout; cases hout
    have hout_ne_w1 : C.output ≠ w1 := by
      intro heq_o
      have hfin := foldl_stepGate_preserves_const n post acc1 w1 b1 (by omega) hacc1_w1
      rw [← hres_def, ← heq_o] at hfin; rw [hfin] at hout; cases hout
    have hpost_used : ∃ g2 ∈ post, i.val ∈ usedInputs g2 ∨ w1 ∈ usedInputs g2 := by
      by_contra hno
      push Not at hno
      rcases hdep with ⟨x0, hne⟩
      let w0_init := List.ofFn (insertBit i false x0)
      let w1_init := List.ofFn (insertBit i true x0)
      have hpre_eq := wires_eq_of_unused i.val pre hpre_un w0_init w1_init
        (by simp [w0_init, w1_init]) (by simp [w0_init]; omega) (by
          intro k hk
          by_cases hkn : k < n + 1
          · rw [List.getD_eq_getElem _ _ (by simp [w0_init]; omega), List.getD_eq_getElem _ _ (by simp [w1_init]; omega)]
            simp only [w0_init, w1_init, List.getElem_ofFn, insertBit, hk, dite_false]
          · rw [List.getD_eq_default _ _ (by simp [w0_init]; omega), List.getD_eq_default _ _ (by simp [w1_init]; omega)])
      let wf0 := pre.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w0_init
      let wf1 := pre.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w1_init
      have hlen_wf0 : wf0.length = w1 := by
        have := wires_length pre w0_init; simpa [Circuit.wires, wf0, w0_init, w1] using this
      have hlen_wf1 : wf1.length = w1 := by
        have := wires_length pre w1_init; simpa [Circuit.wires, wf1, w1_init, w1] using this
      let wg0 := wf0 ++ [g1.op.eval (g1.inputs.map fun u => wf0.getD u false)]
      let wg1 := wf1 ++ [g1.op.eval (g1.inputs.map fun u => wf1.getD u false)]
      have hwg_eq : ∀ k, k ≠ i.val → k ≠ w1 → wg0.getD k false = wg1.getD k false := by
        intro k hki hkw1
        simp only [wg0, wg1, list_getD_append_right, hlen_wf0, hlen_wf1, hkw1, ite_false]
        split_ifs
        · exact hpre_eq k hki
        · rfl
      have hpost_eq := wires_eq_of_unused2 i.val w1 post hno wg0 wg1 (by simp [wg0, wg1, hlen_wf0, hlen_wf1]) hwg_eq
      have hsame_ev : C.eval w0_init = C.eval w1_init := by
        unfold Circuit.eval Circuit.wires
        rw [hsplit, List.foldl_append, List.foldl_cons, List.foldl_append, List.foldl_cons]
        exact hpost_eq C.output hout_ne_i hout_ne_w1
      rw [hev, hev] at hsame_ev
      exact hne hsame_ev
    have hacc0_g_le : acc0.1.length ≤ pre.length := by
      have := foldl_stepGate_len_le n pre ([], initMap n i.val c)
      simpa [hacc0_def] using this
    have hacc1_g_le : acc1.1.length ≤ pre.length := by
      rw [hacc1_def, hacc1_g]; exact hacc0_g_le
    have hres_drop : res.1.length + 1 ≤ acc1.1.length + post.length := by
      rcases hpost_used with ⟨g2, hg2, hiu | hw1u⟩
      · exact foldl_stepGate_drops n post hpost_v i.val c acc1.1 acc1.2 (by omega) hacc1_i ⟨g2, hg2, hiu⟩
      · exact foldl_stepGate_drops n post hpost_v w1 b1 acc1.1 acc1.2 (by omega) hacc1_w1 ⟨g2, hg2, hw1u⟩
    have hlen_C : C.gates.length = pre.length + 1 + post.length := by
      rw [hsplit]; simp; omega
    have hC' : HasCircuitSize n (fun x => f (insertBit i c x)) res.1.length := by
      refine ⟨⟨res.1, out'⟩, (hsim (fun _ => false)).1, le_refl _, ?_⟩
      intro x
      dsimp only
      rw [← hev (insertBit i c x)]
      unfold Circuit.eval
      rw [(hsim x).2.2.2 C.output, hout]
      rfl
    have hlb := hsub_c res.1.length hC'
    have hsz' : C.gates.length ≤ t := hsz
    omega


noncomputable section

abbrev Cont2 := Trie → Nat → Bool → Nat → Nat → Bool

def findBit (R : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun lo => lo)
    (fun i ih lo =>
      ih (Bool.rec lo (Nat.add lo (Nat.shiftLeft 1 i))
        (Nat.ble (Nat.shiftLeft 1 (Nat.add lo (Nat.shiftLeft 1 i))) R)))
    12 0

def stepRead2 (k : Cont2) (db : Trie) (id C F x : Nat) : Bool :=
  Bool.rec
    (Bool.rec (k db id false (setBit C x) F) (k db id true C C) (Nat.beq x (nat_lit 0)))
    (k db (Nat.succ x) false C F)
    (Nat.beq id (nat_lit 0))

def stepR2 (k : Cont2) (db : Trie) (id C F R : Nat) : Bool :=
  Bool.rec
    (Bool.rec false (k db id true C (setBit F (neg (findBit R))))
      (Nat.beq R (Nat.shiftLeft (nat_lit 1) (findBit R))))
    (Bool.rec (k (db.set 64 (Nat.sub id 1) (some C)) 0 false 0 0) true (Nat.beq C (nat_lit 0)))
    (Nat.beq R (nat_lit 0))

def stepHint2 (k : Cont2) (db : Trie) (id C F x : Nat) : Bool :=
  Option.rec false (fun D => stepR2 k db id C F (Nat.xor D (Nat.land D F))) (db.get x)

def tokenStep2 (k : Cont2) (x : Nat) : Cont2 := fun db id mode C F =>
  Bool.rec (stepRead2 k db id C F x) (stepHint2 k db id C F x) mode

def stop2 : Cont2 := fun _ _ _ _ _ => false

def runWord2 (W M fuel w : Nat) (k : Cont2) : Cont2 :=
  Nat.rec (motive := fun _ => Nat → Cont2) (fun _ => k)
    (fun _ ih w =>
      Bool.rec (tokenStep2 (ih (Nat.shiftRight w W)) (Nat.land w M)) k (Nat.beq w (nat_lit 1)))
    fuel w

def runW2 (e : Cont2) (W : Nat) (words : List Nat) : Cont2 :=
  List.rec (motive := fun _ => Cont2) e
    (fun w _ k => runWord2 W (Nat.sub (Nat.shiftLeft (nat_lit 1) W) (nat_lit 1)) fuelW w k) words

def checkW2 (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat) : Bool :=
  runW2 stop2 W words (loadF F fk .nil) 0 false 0 0

end

section Soundness

variable (a : Nat → Bool)

def HintInv2 (C F : Nat) : Prop :=
  (∀ x, bit C x = true → litVal a x = false) → BitsFalse a F

def Good2 (Q : Prop) (k : Cont2) : Prop :=
  ∀ db id mode C F, db.All (MaskSat a) → (mode = true → HintInv2 a C F) →
    k db id mode C F = true → Q

theorem stop2_good (Q : Prop) : Good2 a Q stop2 := by
  intro _ _ _ _ _ _ _ h
  exact absurd h (by simp [stop2])

theorem tokenStep2_good {Q : Prop} {k : Cont2} (hk : Good2 a Q k) (x : Nat) :
    Good2 a Q (tokenStep2 k x) := by
  intro db id mode C F hdb hinv h
  change Bool.rec (stepRead2 k db id C F x) (stepHint2 k db id C F x) mode = true at h
  cases mode with
  | false =>
    change Bool.rec
      (Bool.rec (k db id false (setBit C x) F) (k db id true C C) (Nat.beq x 0))
      (k db (Nat.succ x) false C F) (Nat.beq id 0) = true at h
    cases hi : Nat.beq id 0
    · rw [hi] at h
      cases hx : Nat.beq x 0
      · rw [hx] at h
        exact hk db id false _ F hdb (by simp) h
      · rw [hx] at h
        exact hk db id true C C hdb (fun _ hC => hC) h
    · rw [hi] at h
      exact hk db _ false C F hdb (by simp) h
  | true =>
    have hinv := hinv rfl
    change Option.rec false (fun D => stepR2 k db id C F (Nat.xor D (Nat.land D F)))
      (db.get x) = true at h
    cases hg : db.get x with
    | none => rw [hg] at h; exact absurd h (by simp)
    | some D =>
      rw [hg] at h
      have hD : MaskSat a D := Trie.All.get hdb hg
      change Bool.rec
        (Bool.rec false (k db id true C (setBit F (neg (findBit (Nat.xor D (Nat.land D F))))))
          (Nat.beq (Nat.xor D (Nat.land D F))
            (Nat.shiftLeft 1 (findBit (Nat.xor D (Nat.land D F))))))
        (Bool.rec (k (db.set 64 (Nat.sub id 1) (some C)) 0 false 0 0) true (Nat.beq C 0))
        (Nat.beq (Nat.xor D (Nat.land D F)) 0) = true at h
      cases hU : Nat.beq (Nat.xor D (Nat.land D F)) 0
      · rw [hU] at h
        cases hu : Nat.beq (Nat.xor D (Nat.land D F))
            (Nat.shiftLeft 1 (findBit (Nat.xor D (Nat.land D F))))
        · rw [hu] at h; exact absurd h (by simp)
        · rw [hu] at h
          refine hk db id true C _ hdb (fun _ hC => ?_) h
          have hF := hinv hC
          obtain ⟨w, hw, hwv⟩ := witness_U a hF hD
          rw [Nat.eq_of_beq_eq_true hu, bit_pow, decide_eq_true_eq] at hw
          intro l hl
          rw [bit_setBit, Bool.or_eq_true, decide_eq_true_eq] at hl
          rcases hl with hl | hl
          · exact hF l hl
          · rw [← hl, hw, litVal_neg, hwv]; rfl
      · rw [hU] at h
        have hCsat : MaskSat a C := by
          apply Classical.byContradiction
          intro hn
          have hC : ∀ y, bit C y = true → litVal a y = false := by
            intro y hy
            cases hv : litVal a y
            · rfl
            · exact absurd ⟨y, hy, hv⟩ hn
          obtain ⟨w, hw, _⟩ := witness_U a (hinv hC) hD
          rw [Nat.eq_of_beq_eq_true hU, bit_zero] at hw
          exact absurd hw (by simp)
        cases hC0 : Nat.beq C 0
        · rw [hC0] at h
          exact hk _ _ false 0 0
            (Trie.All.set 64 _ hdb (fun c hc => by cases hc; exact hCsat)) (by simp) h
        · obtain ⟨w, hw, _⟩ := hCsat
          rw [Nat.eq_of_beq_eq_true hC0, bit_zero] at hw
          exact absurd hw (by simp)

theorem runWord2_good {Q : Prop} (W M : Nat) {k : Cont2} (hk : Good2 a Q k) :
    ∀ fuel w, Good2 a Q (runWord2 W M fuel w k)
  | 0, _ => hk
  | fuel + 1, w => by
    change Good2 a Q (Bool.rec (tokenStep2 (runWord2 W M fuel (Nat.shiftRight w W) k)
      (Nat.land w M)) k (Nat.beq w 1))
    cases Nat.beq w 1
    · exact tokenStep2_good a (runWord2_good W M hk fuel _) _
    · exact hk

theorem runW2_good {Q : Prop} {e : Cont2} (he : Good2 a Q e) (W : Nat) :
    ∀ words : List Nat, Good2 a Q (runW2 e W words)
  | [] => he
  | w :: ws => by
    have h := runWord2_good a W (Nat.sub (Nat.shiftLeft 1 W) 1) (runW2_good he W ws) fuelW w
    exact h

end Soundness

theorem checkW2_sound (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat)
    (h : checkW2 F fk W words = true) : ¬ FormulaSat F := by
  rintro ⟨a, ha⟩
  exact runW2_good a (stop2_good a False) W words _ _ false 0 0
    (loadF_all a F fk (t := .nil) trivial ha) (by simp) h

def F_3 : List (List Nat) := LinkN.enc2 3 4 (LinkN.rowFun 3 f_3) (List.range (2 ^ 3))

def c_Kw_3 : List Nat := [
0x100002df6e005b4016c555ac000000000016a3dda6d0000059c016600000000000000000000000f4790000000e300002ca0018800b60000002c878000500000000000163b1584000021002c000000000000002a4000000000000000000015f07001c40000000015e00386bb5c0000000000056c000000000000000002b4000038010006f80000de6e800001a000000000000000000001deb20000000000000372b00000002ae00005580000000000000002a0ec0000554000000552a600000000000000000000000000000001d54e00000000000000e4e800531cce4a50054aa2712d1c00000a853db60000290014ea680298a36d36696d8005280149000029000000028e00001bd44593728400582b9b5409f0051a8b440000000000050e8541000000000005000000000000000000000000004fe7d3d00002781d001580000000000055004ed3c006b800000000000006c004e80139000000041002742d382a00000d600001aad49bcd80000004d400000000000000000268000014c00d30a800a4d26880000002003666d04e090461c0000000309926d9f31004c0009a00001332f000025d2d96000012b004a8002794a6250ce000024f26358000000000000000000000000003364acc4bb2d94960000192381bb218ec600490009591c88012100481291f0000000c549c78011d8e1463650000000092002440000000000000001aa343f1f13c0000348bcd0c4004663117002411f160000187150045000670044e2511000000000882391a3d0030a1f0e4606c2636030400812008081617,
0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006080000000000000000000000000000000c0000000000000000000e780001ce000006a4ee6f3116bf000021a00e5c3216000072b93c8e380214661a0f00000000038d090000000000000000001d9378bc4e1f080000007078000006ff7c00deef001bb00000000000000004c8441e0cbe170b4588a000037400dcee000000000000263292d7b0544c136f035e00000000040a0300db001fefe5dbf574fc15a2001b5110e801b45c92b67b2d880001b0d7ebb5a00006b0420a12bec01ab0280c1200006ab53a8d380000000000001a6000000000d280348000000001a3000000000003e80000d100343a0000000000cfe78000000677399b00000019a006640000320803e00001240000cc000000031a1c0000000032e867c800002a00000c40000000320f002e32c00cabe1ee00000000000006532600000006600001840000000300e000880000290f1200000c900322007b0c96f90c7ad80000c72d56800c680000f50000000f4c600000470000316853000108f3003c800000000315897880000000000000000000106f00000104ef002cc8c004080310b24061ddc2876800000022ac4fe00002c001860061708000060c0182c0803000057dfdd85f75df9d57d005f1d2aebdde80000005e6f1777400000000000000000000088ad001faece7ba9f4f8000c5d1cc5e0000087732e8000000b92b0b80000396e3700000156000000000e4,
0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a7d2e8800000000000000000000000000000000000000000000003a000000000000000000000000000000000000000000000000]

noncomputable def c_K_3 : List Nat := unpack 9 c_Kw_3

def c_Sw_3 : List Nat := [
0x123200c608c121a1440319a1ac218cf0003000746799902c0202d0e40081dc8b002054000371194024381a93e27a4f00015c6aa3900888e1c80f03c8001642c101a0d0123040018003a33c180c13322186b0e411e4041a8042003fc1519e0001b88c8b121a0446090e21a000592ab22c0448c11722c000592b82680d4a2944286000ae36226600c048870d210c530b200e02ccd0fc0ca1601986d0dc0ec6b8a20a60387c8002fe0ad019a308e464348d10006004293833a0186899a0001b88b8d0000600c91333360186819a0001b88a8d50006007b9343380386a8f90001b88996100a6401d1d301811c2a81e0260c4008b804e67c688d000c6686a80e1f2000c00280323f0cc8004461317706e41ebf5229600861385d8030122f081902001329129792a2048a88700b21bc0018041ee10ae80117017c4b82718e0012284c4983d4ad0011702cc4c02718c0012284c4a03ccab0011703b84a82718a0012284c48c3c4aa1080926d0839590343ec001c4234670cf19a344428078ba17a224dc9b836e5640004c3363b4008b8108550768720009142624c33e3f4008b8168558768710009142625033a22c45995098710e19c238274ce29590007187e1ae2b2000d28fb35a564000fb1746b0ac8000962e011810332014c80ba1720a88590a0006003196733e02c6e88b32a3f47e0fb0922e0ad16033400276959044040cc8053202e8e01be37874c85160000600c995933602c6e19a0013b4df95a02006c029901746fcde9bb37474ccc800300650ad19c0305747c8009da6f4b00fb1166547e8fc2c4584b004917000276bc82ce69cb38004ea67cd29670009c8cf1a42ce0013899d34459c0026e1f23e4b38004da670cf9670009accd99d2ce0013419a33459c002673326c8e9800392654d89d300047cc81b03a60003698035074c0040a2ce684b39a9092664cf0f932a6bcd319035668cc01aa1706ccce19b340002879d3,
0x149a945291a217a0687d90720c4145e9590006887c8a501e2e84b8461302d44a8820e400123a4d4a29487b0f814803c5d0ce19a49c0024749a9487b0f80981c86b80c02e1a06f0430d21440309a01214c0713725c1244d8181f21043119e0260787e00b334000c001f0aa2ac9a0160604580110e0100a86099f24a0008c86e0561c4178310022e0689090a2018078ba19c3340380b33449c0692c1481c4390a507005c3409a01214c0713725c21c4d8181f21043119e0260780018003e1545593402c0c08b00221c020150c133e3f0840002321b8159a324a00c928001ac824158d01a43504d0011700c44d04519400123a520983d4670011700c46704519200123a520983cc668011700c4980f219a00126a520983c49380f1740bc4d03124e334c50012582903887214a0e0840b81061d46b80c02e0b87085e0a00347e0009948018820f7869452902b1a64b8078ba05e2686703125c6340092c1481c4390a50704205c18c2ae35c060170ce57c578930823f0004ca400c4107bc74a40ac6893701e2e8e49c838e7180019a338678d00f809a4b0259cb2b2000159a31f24208510520c2f4ac90800046a651c434435c1a80439c7347f03022c438149371f2044010c017e2886b83b054470000d405633d049250022e0420a71d413cc41522f42408504c3a622c2a04833c3f41f8400523e4768341a82dcce00532013411822036040cc91802e30c2184e0000ac67918238000c001d0186640301400a6401d1d31f83406a96133400111a242301b88c0031225e4a998924a248c09553160ec050240885741007616c0bc6b00919e1d44195114c2c8008b81e64b00d0fb05a1181302c056224ac80099483d23a0949a94903a0b4949387b9170060f81e87b09e2b4000d64568946a0251ac0942f11c0240803204a00132904a2b2f03546781121a230b205100c668331690a60387c80030007c2a85b2660109a00205467c0006e,
0x109a2440888f11c2a81e0e20008090420c1640142a96527e0d4a096c2563d0540f80d65fca699d1fc228088c017e1a8788e01ec34cbc0900060243210407a1f4051730f8160090200e20982300d0a6054070550303e43119e0186441785b2660109a0020425445c81400c668ce0fc00046c268691ee801013100061dc7494a09e00c0484a1106d8050240f81b4004ca44a8ac1517b0a614c508d900132912a2b4048201517f0e200c0486805c05c9b91c092002653c378e8018822241e948158550060241283e07a1f4278e9014090740009948951597f6f0df81505302c2280405a1c80103b9160040841b00f1740a8638c6000134782ef0a2058450080b43900207722c0081083601e2e8150ca1923bc6f8c5100064141990006000599a1f80003704d77812c298a50003e4150801900300e8053200e8e98491a0354b08190506640002a30002c2899a1f812cac8001f268c298d22483bc6f8511f80c8cd0053200d02595914a12411822036040cc8001f21bc150053200d0860de0927286e90b1b806c08199054330410071f812cac8a50003e5de851050064400c823012cac8a5332000c0006028014c803a3a63f0248d01aa584cd0001f28903702a02c7300405a1c80103b9160040a84d81033224400119092048100250c81285e1080a2018388cc1044a42312f16a4b47a1261e212cac8bd1481043119e22e1240380b33414c0700d0303e40981e1c03d89a96620c670540f82724148699d0006000f8551564d00b03022c00887008054304cf8fc00046437091006244738921d62ec6880a30a41c0480099480c152244548b916a291a84200191f12660c270e60003591222a45c35013907022444880001642c15810636a0d4021422805b8088022285b4004a816002002a0a20a5d037012040520bb14c2fc1380180912239c490eb00132901a241a85e012a2945a3441684604c0687d82c056224ac8a414a00123a09,
0x10140d40494e1b453cbe8420ac002652004468210622e4488a8bf87500646c75065066470248001ac8211517c2f40ac1a835008404800ff0012a0040b10b40582d163000020032aa6a88041d0011703b8658780741481919a31c4c42e1340040849d99833e014c80490460880d81033214c0004c2340247b8550022e02f8261521980888c0800a47c8f00d41e88310f11a3505b99c00a6402482304406c081990a60002611a0123dd5683a00a6401d1d31f8124680d52c20008d06e0a6268198650140902e857024080380590183580481400c6686781501c3e43787508e000c00280321fc008b80aa14c7e1990013297820e402131779a3412bd17b91b08a268198650140902e85702408038059018358048140c033c3b86f0ea074cc80030002c038451f8668004ca5e08390084c5de68d0491b0dc11c2a8552a0002652f041c131779a3236c41c287501a20c3a86102a3e47e00034646c2386b4541dc008b80be5787089c0523e47815c2b64d85b99c2183f00004c5e8bdc8d86f0a60045c0b130c000262ef732910258131ea1d8008b808a01c0581e0381102581400c6680a80e1f267c000103326002980c1f8002652f0098bbcd191b70a5f98805501a20c3a86102a12c0a06000e114008b80fe064141993341100e01f33e3e47e000994bc0262ef34646dc297e4441ac298111181e08a97002c154010532de002540024048303101111c2a81e0e20002c90120c1600142a8160f02345508f000018012024182c42980b00e114008b81620e0b0091334000c001d018014c803a3a63f0248d01aa584cc8000dc68d7820f5fabb9118510060248482e0ce05c1d95108c0026522244a8ac1317e0961603e00a048048100532a200265225456098bf02a08c0584516a0aa0984c8020421dc0299007474c248d01aa5841b8cb01e2e81509708c0340c0f91302d42086233c11c001800500644005112a2080384b1f86640006e,
0x122c00872004072338668070c004c3199f1222a0cb19d000600030140f60f81a99a1f80003717f402094698260343ec2280512c0dc3502606a0b41602b2b23b40004c40283904a064043dc138011701fc1b819050664791281445ec4e0350e404c3199f054034308f91f80002617f4020956a86b48ec601204500a2582e13406e2f42099713a6088f19e0d4098548660e401c300140f82843c83c022448b41492ee240698f7338308718a315c4743588533a0e80411600439002039334034308130c667c0018001c0545684f1f23f01509106a0003717f4020946782304a014090090d8278210030440b8338c32e4028268003000740603533206c000260d05e91182004001400181012024028001ae088120050000a40d8b906a0026580507c2b03a0810022e013803012190198800762802c00a04820c2106c0e62081b03a0aa0208b0021c80101080f1740a8ad0400523e4ab054090678aa03f0681481919a1ae3e8a58d8114130e980532012411822036040cc8530004681a89e0840281a80904820c090200ea21c3988204c17c4c8b31b62d03a08114e210008b804e0d81d055010458010e4008084078ba054568ab1540a40c8cd10a09874c458540906787e83f0800a47c8ed068014c80490460880d81033214c400002345f04503d1581d04080117009c018090942201d8a00da0281208308427c3988206c0e82a80822c0087200404203c5d02a2b4100148f92ac1502419e2a80fc1a0520646686b8fa28e518261d300a6402482304406c081990a60008d17b100048100750e62081305f1322cc3a0811b05f0538841b46106d8b40022e013836074154041160043900202101e2e81515a2ac550290323342004390a09874c458540906787e83f0800a47c8ed068014c80490460880d81033214c0011a04e20c0083417061c1383f00a6402482304406c081990a600177398234208ba8a02a2002650272f220083825,
0x10005e467810024024380590de000bf38401427c2100a09a06c101070443484e0291f24e82419e00c0c8cd1320206641a8001a81bc1880e02a178280351f20804400502e0b80501b0881f84a0280620006a00870a1b817800300074060170ce6644309d15e24c018222381240501b0881f80b03533c0006a3850dc8c0690280240243204a1780140017e1aa0045b02f0500209a002266010108011703d43b01a1f60b41602b2b21c80380b3340340c0f90543b44881303c000c001f0380d4cf8fc000020372310622d83b01a1f60b41602b2b23b4008b80620bc39007016668068181f20a84881303c000c001f038110ae8090500209a1330080280d83404a014181160040e42b83533e3f00006e054dd8bf8261ac0880a80e1f20500319a0006000f81c0fc574048280104d0011330080e40b02633e0d40006e2fe3500402506800c111222420006a0d25b40580b1710b6000032b96c60210702802c0208285a1462b86206b10a6742d9330084d0010392ba0243f09403807ccf8003000180a07b07c6681a8000dc5fc040251a6098070150bc1401a8f904005c170030440d01991c092002542000dc098bd02b01e03c5d1d23a27401401908e030cc8ec2461c80380b3340340c0f91f80982d9330084d0010620d210c8c0492402bc4e88633c0800b86806a244150050012a10006e04c5e8158d50680045c0b107063cac00009888d222304a668c1401a1f61444b02f06c0b44882c056224ac8004001b911a0241e3dc130be006088328330760e80411600439002039048158090090d8278000262f41b9bb8230ee0687d82d0580acac8ed0022e03f8370e401c3000d0c20547c8130c667c150910320a0cc8fc000600030140f60f41a99a15a4680182204a0141302301406c000260dc5fd0082a0482c8531cf00a0045c0f325403c5d02a04e1709a07a20c1e41e0112265ac6c8e802a090280c21c628c570c40d62141d008,
0x41280100a028010000000c4000001a800826835000000158011ca05c0180f00215c0102600c0280006e0000e0258370ac0280c8470343ec1682c05656439007016668068181f204c0f01c160010cf8003000740605d0460081a9991f80a8768910001b9bb806128018002da0080b80300059a00c1c04b06e1580c8470343ec1682c05656439007016668068181f204c0f01c160058cf8003000740605d0460081301206a6647e02a1da2441880414200c050001a4018078010742f8048100221341a8e60861a40102500a028002031aa010078010742f8048100221341a87d1584643700204a01405004000349bc00303a0302e8230040d4cc80030000c0b0910ac09818812014000693781a8010390070160340c01303c0705802406467c7e0270b801038805028018cd01501c3e41a87a20c02046878074024080110dc028150006f0b6c2602a4021a4018030440cc0111c092000690d40560481783002015c4f80a0b20c4250050005ec010e4004001aa81122c020002ab0204d004000570010020010005740100200200059808010004000070120e4050009520040d801012000bf00a0221b444005014000bf1780120380a85e0a00d47c8201ca1b00b82e208014088580240240017e2f45e00504600a054070f90fa0f4018220200500319a0006000f81c33e0d476016050028188010005f9bc0d202209c181160b84d0548660f44183c83c022008600bf0420bc39007016668068181f204c0f00030007c0e0280140f82703533e3f0150910620040017e19e0400182220640802810000350bc81b17647024805]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW2_sound F_3 c_K_3 11 c_Sw_3 (by decide +kernel)
def F_6 : List (List Nat) := LinkN.enc2 3 4 (LinkN.rowFun 3 f_6) (List.range (2 ^ 3))

def c_Kw_6 : List Nat := [
0x12b5b46cdb2001b1001323b0004c5b0000006bcac0000000000001ae6b400001306b0006ac006a8006a4004bc834b92d00000000eb6a0000584b19c0069c002ad2c000003a80000000000000000000000698000000000000694000000b3a4e8001a4001a36892b0005102000198006852a2a882001a0194004a40000000000000008100000000000019f67800001280319d39c000019c66c000002d12880001270019a665980000000000000e6394e4000000000065c00000000004900126658a965525001941200038d24388000000048c000000000000000000019300192644000000011d9063c7f6398d000461f864488a8484e1000000018c00000000000000000000001200011f0018b628e062588478df000000000000000000000000000000000a72991d47000000a51f47c1ed870011b61985000de0011a000a428d190018460d18000006080000117000000007a459810007937580000dc000001e17f45400000000017e0000036c005f40000000000002881a450362857c0017b000da00077099130f000000d9000d80017a18c0018800000000000035d7900178000005dc00000a0000d60617605cd5350000000034c35094d20906127c7600175000d15d1730017200000001715c0005bc0000000448601d4230d02c0016e444d033c500cc32000000016d000001d00000000000003380017d6c000cd0009e2745e088730016b5a89c175101c8cc0010f0010e0016900000000000000000168000cb328c9001670009b4350c598000016532164000000000058c005890b0004f1707158400428702686f000c731899001604255f000c5420c4578452604e000000015d0015c30d5b0006e25cc25689616c4441c110502b0380402806004020400d,
0x10009400000000000000000000804000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002007fc000000000000419595615724cc10000010d052484d130007f9565555454c000000000152000004106d7f503544000000000000000000bdfc7edfa7e5f8541f7001f67d40053df47cc007c9f1001f0000000000000000001024054e5354c1b0c024490400ff52c6b23cfe00000000000014a3f48e2fdef5254851d465140000000000fc511432f85a3edee3e9ed075ec0708d000590a8f92f5eb508217a9e97a000001e7799e579000001e3054070ec000004206c030800078841784007800000000001df000000000077800775dc00000001db0000000000768007640000000001d8000000000075dd600000001d57514174c00001d22f0000000000000000f8161d1000000000000000000bb000570000007c190a40000040000000e8000000004c122e8000000000000000560e4003dc000008c3d800000000c40000055000000000f02400015d00002e150b900000500000000073dce7340073000000000000072c00728004fcb8001c90fc282ddc822c8a71c002253e2d8000f8302d400000000013d0013c0000000000719c52d1c4000f5220000003870cb3000f409c002c9c24ec373cdc13c8533c40000000000007000000000000000000000000000006fd3a0f4003c06a6f8006f4b1000006f139001bb6e8ef3b9b90000000000000000000000000000006e0000000021c00000b04e0004dced1a4001481e218af00000000684d8004d400215b721000001340000000000001b6001b52b933,
0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000205810000000000000000000000000000000000000000000000000020325400000000000000000002020000000000000000000000000]

noncomputable def c_K_6 : List Nat := unpack 10 c_Kw_6

def c_Sw_6 : List Nat := [
0x12840a80d1432840025415a1625c45e8150b40a80d0590012a0ad20015e5c0419c10340300a8432686d84c000950801070ad2340147d90836a374b81ca2fa740ec098106468681cd0185c40101f35e60c678b50023e429172006504550e31c8394c28d61ec750508563ae36c5d9d93083641f9d62fe35c5c9d52024144f8302800b90299d00047522ca82b6650008f916a13c2910f0009142624c1ea610008f92781cc290710009142624a1e65fc008f91641c8290cb000914262461e24040819b202400cd000098668ce19e1f22a8028fb0b410c3300c2e20080f8aa0f01700011d95056d778f72e4004490f91642744106d13e0c0a008a0e82b4620052062885186c232374508563ae0b90299d0004745915b1ee024b8805004310569030d80300f8aa0f00a8bf8cd1e86103a084382068830e032871c538d00b8148019413443c4b90331145c4e60011f27380024509892527a5274e6146112f00a008a186c01807c550dc0012a100a05008558ac97f15a30c028022841640601f1545fc004a840282c021573080a88d185308000ae362382040cd901200668539201c0000263991f26888099a02066c2c0032820a40004c1e03c87a19a33867a5490620c748fd9fa3f27e0fba053f8668001c633a794cd00034a66cf219a0003eca09e3334000258f90c0010e980d3a23e40e01b09812c001cf03c688eb80e336418e91ed3d87ac101413b4704a00009da6684f0043a6034e88f93ea7ccf8a05096704001cf116674ea00e334500004ed37e7680207501a7447c9f43e47c0f7a053a6000e781e25475c090813ac002769bd38277ce08004e8764ef1c10009c8ec1dd382001389d73b47040026e3ac760e08004d8754eb9c10009acea1d538200134140280704002673a67a502800392748f420500047ce89e740a000369cf3c08140040a38276c56040040744eb14039e798e91c13c47701e0412827a8ea1d33b200287a05,
0x12640a80d0a32306c80280218830cd8800950015050fb01409c2f82806a75cce8001ee1a48c8494162ec028021843144c08301855c0f884382068bf0bb3b2034e892f00874c4899909866025997000eee5411a0de3d87d9710012a0040b1184030d48c234e25800006406810040af1e8000e78182f675c040d4280000371171ca000e78f52ec750040d3280000371151c8000e78182f475c088d83ac000371131c615c3b9d9000108069d125e08c3009e0ea73c299d30007110023062236c0280218c3144180c268210e081a234002540084008386b8130283f0468be1ae002650f648868111a4749a894bf0d91ae3e014858048070160b802e0200580e2802f0038123ac0002100d3a24bc0d86013c1d4e78533a6674001c46232a46b0032823304384f1121c4658b11ac000bf0f634088e6524444a91c6a24d1ae1a464019050000211cf03c0281382b3ae4083f84933a03c4307007419c3700900c2504984506c0047c82f06200ca089f15a2a8000d42fc3d8d022399491112a4749a1306b03608a040cd8ff1fc528cd0011f20982e80034088d222470983d4568103361141b07e06e0047c8260421a84719a00068111a4448e130798aa02066c22836322714708880620047c8f42d63f4cd00034088d2224d098924788a115452ca614d334000260f913e4188089f060500bf8d7172754c20d907e758718e41ca614828d61ec750508563ae36c5d9d905c814ce8ad1a40018891d25e0047c8b213a2084b0f419a4bc610bd0540682c8050045c49e194006504550e31c8394c28a10ac75c6d8bb3b26106c83f3ac5fc6b8b93aa4048289f0605006b0f63a80b90299d00047522ca815a030330dc086170291b01441d0450011f22b40f8c12b86041501a1f45080024509891924a4a49893c7bca82b42b49e00c35a6b0b613c000919250f700cab5588086b6124568011f22d4678eb09a2283a0ad1860002624c49e3dc56809,
0x1334540930490a46acad9332be3a8608820da4d46301512a3090209f040674a00003443d8262ee1e72a05890801e2b83f9360e0670058260023e49e9022060e8a898600e6744f800344131784ca774e85bbb7919e9308390604a0e40c8183ae000451cf0247580002877433c153c223640c1207f084010e980077446c3788a0fe0902484201a744690043a62449484c348694e49960964a87408a066000e788b10070cc905e3a80480382f0640047c8360c6674eb0000983cd00a05418461221a10a43986a83028049ce118f1041b4210f600073c1682c3a6048038881c44c4220c202066c5393a0d4238cd0320023e42919d3ac000d104c5dc3ce540b148a3a80194113e08813832062220008f900093926ba008c3d8260dd0000c0ba94039e14c689d30ae450ec800406839009191824b8608fa00a0082c82a034454511710012a1018044145683600500441c9906c300030560ea0012a1018044142c1ab0a200a008841332f82e8ec06c01807c751150540685103b022758b891c22815cec80095080c022072321a45192e1820140105901807cd71170012a1018044122c0ab8a218c4d4028022062885186c2323740601f1d41e4004a84060110795b23803c7791e1d84700002a0508951617d2600240308d2905180002a994338bd91a012018a39450013286a0ce2f23f0098142923f0468be0000aa650d517604c0a1491f82345f00909c16c829060741205b05f0140a01a9d71860181001b08c3cc9113b0c8154ea84707a01c091d60023e45d8103361ac4389d02c0200580e2806745f89011e668000f72321a50591801e1a4640ee2160001422b4580a8679060260508f91c2362bcc50ef01e0f03400099482d12a2c054b38828092142184d0b018e58c768001ac80d12a294560ac6184d26045c028022e21641501a14430c004a8412014ad0c409a4c0c102a034460028022e228c839b31f60025420900ad78618bd,
0x14021b9158f849a124cd19c4883c4418130283e09811a186018968401f81045e0831220f01a0750003d900a2b34089514a2f4628b1880980120182705b0d003c570a42a07d9028d1176278100910780d03a8001ec805159a044a8bd18a2c6212a041805004308628981060306001f1087040d10e0120181010d1e03249c8004028ad17a3145833a5402b13c144371060000a115a2c44433c4880328227c2797f33e4a0bc8b93aa4042488a38c140329271cc35418140084674000f6236bd91506f0a44bc021d3098148002012341d44a8151ae26c7911c1441e43609c0065041082b04e3ec200ac0009387c0f4488829788490c068c500563ae3188200d3a21804f07500874c0011a2381bc260f624c08c8201b01a74497891252130d087500874c001cf03c75c090c13ac0008d3c518c5388100d3a20b90299d1ca390718d2000469e2bc318231860800234701e2bc3238408019412222dcaa1230e62d0320553aa548c60461ba0286094e07a11c7506500e460001cf0300d4069d105c814ce8e51c838c691d700046a6520b4588910022a7863bc810a900046a651c43443a8fe89f0006887c8a90262989b91e1de000c022c2f0890bd20304e204048bb09c16c8290607439c618061cc4a032800787329e23bd78280d059c5096034e892f046318300043a61305484b1020008d3c30de348d011207e7588200d3a24bc300043a61305484b1021480011a786804630050042542d0430cc1e06203b0227585181b02c020a0061070754001cf0a6344069d105c814ce8e51c838ce9800234804370521f628c2004a02c020a00610707541a82800073c0f1d701a744728e41c61480011a786471e29c0400304069d1046010e98910982a425881000469e191c3808003785201a744690043a62284899e1002cc2f04c15212c4085000073c0f00a07c2a0eb80e0160dc3f0011f20bc1910704248c520a60120190120102066c3508e,
0x10e421c0580e2806740002b0d2464268961de080df1671443085e0c00ea05c4310a02c020a00b02cc0ec088123ac000158692323543c8df1bc7f8a880900c230608070246748c0fb0cc1e05e8dc00a008368962581e46203b0227585181b02c020a00610707540002b0d2464d184c1a829c8c0a70c402c070640aa674768c71f628c0d816010500308383aa0001586923268c260d41a23702886f1b800015a4d1ec800d18d31823047810d08e2c04d0db08a001000f649a68c15a231a637043070012594b21b81924e42403e08c0dc1080328227c1102b04e0286319d0023e49d9220004687b24749668c1584c1a88a053803282558aa0a72a6480a90e00003d815b9909a36c0490c2160006b0d41a4b546c8050043080a9a612c4b03c8162b46a88b0c40801283a83b01a7441703040a6746a0d30105006c0113ac364000052348146892f00874c260d10008143411a1b25dc7a9d400073c069d105c814ce8e51c838c002050d0468370d106836c3285018c0286e83d33a001002304468a9d00f6098934608050b410c000b2160aac5e8430cc3700280217a002540b0010804029590b2014010591f4002540b001055c40881028518078511323b88600900c3047e091078002652034168891222c4563506291f37a03c1e06919404c0a1ee0a21bca400099482d1122c2f034c6080900c2ec2705b20a0026522c19c82d1282a1722c87d80095080c5820a1442c8c70370423ec8405824a0f8009531f200123a4e1ec670d11a108cbb87986c0f228836000406012540b04142c80503e090040cd87e06e0841401913005c040620707546d0ba3b01dc2b9d90482a831836016038a00753ae000e788b1002cc2f00328220cea19d0003d90086e1e88ac7c24d098124cd19c4882780480640625049a0002066c228d90380904c06306c1881c1d51b42e8ec0770ae7640c8281641c80b808280000e781e01409c1599d3ae1d4000f6,
0x109c16c004ca19cb3c1500802c288610150f00080d8b91182440e8471ba1201f04606e0840582a0cc164a00001a4140e788b1002cc2f00328208815827014318008f90dc27cce9d4000888d184c1ec9350011a0de000020243a673c2a01701c500002227788908d8511b2018270681dc03c570a4026050980170a84687e0bb0cc2304881d032060eb80011473c071400ea1442804707a1247887d0160982e8032820c81882f33a001111a31f03d9268470dc0240304e0b62bc078ec14a288610150f00082004a17204c0a1302343f05d86603805c2a09103a0640c1d7000228e780e2800a8002227868addd3bc400144610150f00085101b02c1501a8183ae000691cf01c5002c800786ef10011a054024b01090ea0a8378990dc144430000561981882f00e0e41d8663ac0047c8360065044f8ad1544841600b0a8058510c202a1e00103503075ca019d1b6204228ea04006c3f82d000010118750b20a8e99cf0f200015a2310c004aa9211f20d81602d05e338038390761980a8780040a4eb00000808c3a85905474ce787933a00015b991ee204028950b410c000b25561e00280218425c268ab0181287d81b06a060eb80000808c3a9d339e1e42c82a0000ad048080cc024378990dc0006b0d459a06804806038068378990dc1441a0533a6000ac1cf0f20001591b0544bc021d30980a800118234164069d105c814ce8e51c838c001182341b8150340a2424420bc18014ce98002b073c3c8000563548d81a0f01981501a0b20300f92b17a008408c20012a004201108030421c10344ac5e80218435c2012d186300870f00ee15cec80900c0704d0b004a31c768620707543808602e034e882e060814ce89d1a834c041401b0044eb0000561a43c8c300c05c310250223a8258123ac080140353ae0382a8fb14606c0b0082801841c1d514e2583c8000561a48c89d006504ab09d02c0202788900e048eb0731681902a9d5,
0x11f60a42206f280000020230ea74ce78110dc2802c9d633a0007b91a08e8280f8571f82ec8d0661182441e0471103385580c02a1e00101f1f601c1c86e140758230370c027c1113a0fa17005854000010119d339e0200b0a2052110378750be09c050c61001642714033a001111a30988b02482a0180543c00203e3ec1485f04e0280f1d71561bc4d8f20580b4670880023e41e84700e0e4001cf0220941505b008090e99d633a200002223461308d84e2383ecb99cb1d23dcec9711440a44e026016038a005f16c1200502833a0047c84e00073c0c0193ae000d184c1ee46c3722d0b61800501e3ae27c2e82c05a74c0003f0ec758e780802e5006289c1760dc2300b0a2674008f90fe15c148801bc1dc8d0660382441e00044468c2611b4568b0150440de290570b214a2bc0786805404c0a1300783ec5c8200cc001114a8458338bc17a44a15c04806176328348192c46dcbc0f53a803c3402a1181fc8181d0cc1b80c1d7072000310491e21f4008f90ae27ce781200e16cce9d6000888d184c1ec200058f308c144ce80044468c2391b4481fc650691b20185d84137603c331b90000a115a2c6fc1dc611e102a1e00295d12e134002005661bc028c212e1345583b0180543c0020941d47d81b06a1640031a632468370230ea010e9859114001dd06f0c408c3a8043a6164290b53264f4001cf0f20480399d3ac000d18f81ec93024857130094089d60c61f40b8082801881c1d51b42e8ec0770ae7642700000874ce78790023e43709f0481d43f80044468c260f649a16c0b85b1840543c00208012804140000010121d339e1e4008f90dc27c3780044468c260f649a8003f8032820882f0b310022cea02b04e0280f1d733a0007c0f60921ac3c8af14a2885c8130284c08d0fc17603c330680540704881d04a044eb04e000888d18499502c08da250d216c0503e0900a00c9d733a000d18492361a51684e0125845d866,
0x108e6812385404c084019412001ac1199a0161442b85809c4683301c33a0011111b4583c07a04719c6842791a0cc15c2c05403a0640c12502066c5403c2481380e0510160982e8032822a41c01f16c0cc2782d3a6004118f904e0280f1d733a0011106b236be42e1310883881e807206674610b214a04c0a1302363b0078691905103301c1f61600002877446d16047342829128cf0a8024030bb12824c5483b03840c0e86600e0bc1899d000889dd11b08e3c42780900c2ec4a093076070019412983f8cd10303a1980383d1c26740022277446c790471ec6741e0103360ec35823150240cd124000889d10f703e210148920b80a85882c05a000020243a673c1a86006607cce8004441341184f11201c091d633a08c0b8082800002691b1e41a41a84f11201c091d633a08c1981f02e020a0000008090300353a673c1c00044468c1d8630b81f4aa82a1620b0169d333a0d4002223461ac1c0d71080a4490d027e3a47b9d90065046607210e02c0714033a000268f244a3d0348231f004c0a1300ae1388d0660822440e8250227580c82802e020a0000008090e99cf03c0285b99d3ae1800022209abe00f8050881bc7a04a1a20543c0020783105181b02c020a0061070754098141be0ec089d630e150001cf05a0b05882a03e2dc050c600808c3a85933a74c2704103a0011104d234180019412d243c388cb0008887b2ef0540a80b0cc2da5d09f8e91ee7648880328207c2c83001013c44807024758198b701431839087016038a019d0000a02691a6fe1a42a00900c2f8a3945288198004ca2f2138ff88d234198004ca95056c5697e2f60f00998914c4d83818b37e5a0048061761044d1ba1926f0078662704746f00005080d1222a4608b5bf82a0781d0001195f21b87b81f0900a81f00a18c674008f903e0f0400040461d42c84e3a6001111a30980d4001cf0300d4eb9180003dc8c86e4160f0058261381500b0b2,
0x119a17802802088578da16f2dc0307586f19e0c82509b0e23ec1485f0660640006a1e60208303a08e374038b90900f80504606e0045a0730c83e4130210163a82581204006c6300e0aa7540b008280280370113ac034e882e40a6740c00039e394720e30120c8330000d43cc7b0190260503e09e0120c81103304a044b507100e048eb0011f20981080b01c5004706a1681cc320553aa668160b806874cce87b0f42140783a0ce068030bb0cc05c2701c0003cc7b0692360603b05207e7582612f00874c002f61ec1bc0484c0484bc021d300073c0f0090008880b8b90822440e8250227580c8283ae654e403302e0206300a0d8040cd87e06e0840580e2800047c86a0466681e01805400ca08a907607c1683833a198002220d2024488250227580c8283ae31805027056004118f9030674048061761984a0931520ec2081d000888348f10704743b8570b0040cd83b1fe3f8cd03c122094089d60320a0eb84e0820740b80828031805027044004118f9030674002220d23d4168032822a41d81f0ba0841300b01c5001882f00e048eb19d000888348470300f4711120b2040cd8380a81441e0070721b80c1d705a758ce8010463e4200004441ac0f0032822a41c01f0440781585c0008883591b05a13c0c82b0440cc8181d05a74c3306e03075c1c80705e0c8008231f2100ce9d602066c1c0540a20f0002220d63cc0f06003240c0e82d3a61983701807201c17832006504a681f1fe668158b61500280f1d700208c7c84033a758002220d667c2a00328252c0f94a11c3f41199a000888cd83c07201c1e8e133a1b80c1d70780b4e986a334004118f908007ceb0004441acce85102066c1d86b0462fc4808f334001110f703e07c1f00a03c75cce8791520e0002220d6124200401582e42b84e2341980e0510161501d84f056088ce80044446d162f808e3383008f334040cd87e31a3cc0194115208810826056000d12f8,
0x214c009d3006000000020000003500306805c00000620004098140f81d43d87a10a03c1d0670340185d86602e1381001b0b20008d0000260503e0841ac53c002050680043d87a10a03c1d0670340185d86602e1380e0000d446c0113e0443a0739130ac75cc20490c41403284233a00ca09100ec0fceb04c25e010e9808062024060000d41bc0013e0443a0739130ac75cc20490c41403284233a00ca09100ec0fceb0592ae020188090180000006a012004029590881bc2d04302a1d4068000d4024370003207105088304a044038123ac3f4cd0032820305686302a1e0010d629e8141b0011f20284f82c1700d00b9d3016038a019d06a000e78080001a80486e236034019410181741300b01c5000403105e01c091d633a000350691f011c050011f23c8e004502066c358921082fc4808f33426c160b806874c0003f0ec4e06f80a0ea1f0098140f61e84280f07419c0d0061761980b84e0400a4eb1cf33a000350f70180943b85b02066c358bf12023ccd092310044eb0000603549b8a61041b40280212e1347588428073c3a87c0260503d87a10a03c1d0670340185d86602e138100290001a87ba080145c08b1a8]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_6 : ¬ FormulaSat F_6 :=
  checkW2_sound F_6 c_K_6 11 c_Sw_6 (by decide +kernel)

theorem f_3_eq : (fun x : Fin 3 → Bool => f_2 (insertBit ⟨1, by omega⟩ true x)) = f_3 := by
  funext x
  revert x
  decide +kernel
theorem f_2_eq : (fun x : Fin 4 → Bool => f_1 (insertBit ⟨0, by omega⟩ false x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem f_6_eq : (fun x : Fin 3 → Bool => f_5 (insertBit ⟨1, by omega⟩ true x)) = f_6 := by
  funext x
  revert x
  decide +kernel
theorem f_5_eq : (fun x : Fin 4 → Bool => f_4 (insertBit ⟨0, by omega⟩ false x)) = f_5 := by
  funext x
  revert x
  decide +kernel
theorem f_1_eq : (fun x : Fin 5 → Bool => f_0 (insertBit ⟨0, by omega⟩ false x)) = f_1 := by
  funext x
  revert x
  decide +kernel
theorem f_4_eq : (fun x : Fin 5 → Bool => f_0 (insertBit ⟨0, by omega⟩ true x)) = f_4 := by
  funext x
  revert x
  decide +kernel

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 3 f_3 t → 5 ≤ t :=
  LinkN.size_of_unsat2 3 4 f_3 (List.range (2 ^ 3)) (fun _ h => List.mem_range.1 h) unsat_3
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 f_2 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f_2 ⟨1, by omega⟩ true
    ⟨(fun k : Fin 3 => (1 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), (fun k : Fin 3 => (1 : ℕ).testBit k.val), by decide⟩
    5 (by rw [f_3_eq]; exact lower_3)
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 f_1 t → 7 ≤ t := by
  exact size_ge_add_one_of_restrict f_1 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 4 => (2 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (3 : ℕ).testBit k.val), by decide⟩
    6 (by rw [f_2_eq]; exact lower_2)
theorem lower_6 : ∀ t : ℕ, HasCircuitSize 3 f_6 t → 5 ≤ t :=
  LinkN.size_of_unsat2 3 4 f_6 (List.range (2 ^ 3)) (fun _ h => List.mem_range.1 h) unsat_6
theorem lower_5 : ∀ t : ℕ, HasCircuitSize 4 f_5 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f_5 ⟨1, by omega⟩ true
    ⟨(fun k : Fin 3 => (1 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), (fun k : Fin 3 => (1 : ℕ).testBit k.val), by decide⟩
    5 (by rw [f_6_eq]; exact lower_6)
theorem lower_4 : ∀ t : ℕ, HasCircuitSize 5 f_4 t → 7 ≤ t := by
  exact size_ge_add_one_of_restrict f_4 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 4 => (2 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (3 : ℕ).testBit k.val), by decide⟩
    6 (by rw [f_5_eq]; exact lower_5)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 f_0 t → 9 ≤ t := by
  exact size_ge_add_two_of_restrict f_0 ⟨0, by omega⟩
    ⟨(fun k : Fin 5 => (14 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (5 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (5 : ℕ).testBit k.val), by decide⟩
    7
    (by rw [f_1_eq]; intro t ht; have := lower_1 t ht; omega)
    (by rw [f_4_eq]; intro t ht; have := lower_4 t ht; omega)

end PEqualNP.Outside.V_meta_125880__k9.Helpers

theorem PEqualNP.Outside.V_meta_125880__k9 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12610095452197551104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12610095452197551104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_125880__k9.Helpers.upperHalf, PEqualNP.Outside.V_meta_125880__k9.Helpers.lower_0⟩
