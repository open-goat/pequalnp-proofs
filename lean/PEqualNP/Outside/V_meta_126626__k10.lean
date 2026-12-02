import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_126626__k10.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 6 → Bool) : Bool := (6150303351514909903 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 5 → Bool) : Bool := (50592939 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 4 → Bool) : Bool := (4577 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 3 → Bool) : Bool := (89 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 4 → Bool) : Bool := (4591 : ℕ).testBit (tableIndex x)
def f_5 (x : Fin 3 → Bool) : Bool := (91 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [9, 11]⟩, ⟨.or, [10, 11]⟩, ⟨.not, [13]⟩, ⟨.or, [12, 14]⟩], 15⟩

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

theorem upperHalf : HasCircuitSize 6 f_0 10 :=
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

def F_3 : List (List Nat) := LinkN.enc2 3 5 (LinkN.rowFun 3 f_3) (List.range (2 ^ 3))

def c_Kw_3 : List Nat := [
0x1745a382c000d8322f52c4af31b1951b14002b43d5ce6300000b1262984000b0574a8e1cc150190823d4004a6c382b2f7414fb080073f2ecb72c0032b0000073ac10000098000ca800ca65f00000ca000003273d0cd8265eb02bf002be238cc68a0881d0cc98005c8ac9765caf72596dcd684ab7325a4a17168324c8d9faf259aec00c8a069632100000002ba8159e72c0000000c800000000676576710bc7c008120349eb900000ae2b753ab60031e5c31d66d4d95800ad6b4acc009540000000000000000095000000000031c000006680000000ac80000000c6f1ac64000008104f181b6532340000000000002a8009488c9446cc5c0000000000000010a086b127b160000018f1500000274006642bac0f3002af0000000000188005bc0f8083c72aae0000000000000800646b07e50c5000000611180000022079c90d201c4ead1286a18000273123c81d5b82693e005b56c5ac00c464e3805f426ac6614c49800aac001796a936aac430f420000030e93107722a952c002a40092c005a6a8a9ea652b0d5240071dff0ecbc37cbb1fcba5a0007f9972e43a26c7e1a48b1dc000012537856374dc228762a0001a24a0c45536d671749a1d6a5925fd49000658cb5230c2e30b92247919066570a00194915fc59aa464f0951c00001fb2de4490f082da4229d463688922000904ca265452d4b40ba407e8c9320d921c51511f94154348ca61407d170008ff078f9f8a8c00c1b05a89657dc008f704a854200000a80007d8000000031e3c7d4d82cc008ed643196319f037d1c6218f1504000023a8e5f37cb028e1928dc008d991a7c007c540c04004fc0000000a7a3571634115c413f00410987c2ffbfa9da7233110110819025c1000c060700d05804014a5,
0x1dac00000000036ada768d9c00a1400001ba7a3660000089c00001e7000000018789800a1365000d2799e5000007900000364000000015e619b900000a0c000000028cf90011e000006e049894000000028800000b13e1e30000057400001b7000000015c10985474008915b16d3a3111c4e6e600223888e978a213a00078400b95381c9b66113746c00002824d935d8e81468334d00046518135831305a78018d88d11504839ce61eae40b40045db514cd01984112d160008420cb060847050c3880a10018109d33a000025361603606d1dfd7f5e87ee36cee20021e4ca7fb861d33c00d767eb817f0000087040b7db2569153957e3dd149f42a19531280796c5594c1de0fd7d44db02be7c4bcc244893444785f1ddd721b0f910d6d7b0027b6bdae770006b6de6b35ad6758d5c00b767ab72790021ab6c009e17a76c009dc00d58000000000071866dad55ab769d9b6754860c114a7676217d4d7927d782b8c0b63529d400560f60001a3917785800001aa16576d461500350d3ed70000043ed600000b5400d3800001d755c0000000000000000055800000009d00000000000709ccce0000075b4d000008502438c000034c001a9002721bda800000d2c00b50000002384f4a00000000009c4009c349b4f48d1c0000000b4a6f9b800b452e0026d0000000000b426c0000024b469ac000000000000d174400000d0d55002cf000000000084ace00000d0891d04bf00000000009a975d00000a73f43acd0000000000755a7698002433e8473d00000000009a73c84000750305d154ceecc0000074c8f434002f86e83e688380099e0db2c004b5a50033a00339ce3370000054da4cda66cd734b2b3300000389d20000000332b2665b20001602f83152b1e64,
0x1000000000000000e94000000000000000000000000000000000000000000bedc20000000000000000000000000000000000000000000000000000000000000000000103000000000000000003a4003a3e8ba10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002fae829700000000000000000000000000000000000000000000000000e7dee000000000000000000000039e000000039d0000000000000006340000000000000039ce6c000039a000000039900000e60000000000000000000000000000000000000000000000000000000000000000000000000000000000000397000000000000000000000000000000000008c800000000000000000003960000000000000c548a31631621f07410c4ea580000096a5400408a435800a50ee404951cced002f9be395a4ded00394a498b400000000000393a44d5bdc00000000000000000000ff586f6e4b91e438fe3b8de3000bd6f400000e2f8ae2400e2387bcc00e1af200385000000000000000000003b13e4f5c13f96062a90a3e3070189a3a2fa368c7b22e8b62ce10000000000000001bf6f9eb6f5bc6ee8b2162b3f4eb4862abc5880000000000000ea8a5207aaf047e8a4f2ef8a00000000001e9bbaede0f82e06eca26eb06e8802aea0e438ba4fc094d4030d32c8fb0493b1ef80a1c0b01f7fdfb7d00000df37bdeb7900000de01500817ba2860a0090040e000000dcfa0215f000000d777dd800dd4000000000000003740000000000002e70000000000000000037300000000000000000372000000000000371dc000000000036f00000dbb6d0036c,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a7000000000000000000000029ba6a9900000000000000000000000000000000000000d770d8f3c000000000000000000e99efbf4000000000000002fc000000000000000000000000063a983bc0000000]

noncomputable def c_K_3 : List Nat := unpack 10 c_Kw_3

def c_Sw_3 : List Nat := [
0x11fe01071a152deb612b01f010c8191000c1ca3558ab6520ad545aae3b0c7c028004508e00c98a1fec88020e36aac7cab94d00183958ab655c760edb2000a0008f91e3e40647fb220086adac3202aead40060e562ab95d1d9654064f8a2700a000f4a895dc003072ae3aec880fb225769615d0003bca6636324004004de0841d41f0491ec6ec00c881b36544b992000c64b556f2d23faddc4905b30e008009bb45448178000c64b48fdb760204a1049cf29cb0400204532af64837502a251b0a862685244e1e36d810044821142da47f3a75d4000bb94b6e8054392eb50c1305c861370dac20075042285b48fe74eba800177292dcc0a8c450c130b3861370dac3c8760fe475b50fe74eba80017728edc8050fb5204f5b88435d2dbc4ab615d6d9c620fe74eba80024c2ee8a1b800a00c34d4813c6e200126174450895b780f51057cdfa8c45a8adc1b710001d10fb6702a31143135590270f1b6c0cab0c108a16d23f9d3aea0005dd11b6102a31143117344184dc36b0ca984108a16d23f9d3aea0005dd10aeb086ba41b8fb1a601805266418b28006339688c9193672c0bd5c8b9071ee39d3b926e2001272ea6f4dc40022b5d2de5b88002a6a21bc3710001cd430966cca200d00907012450b6914635406364372d85b715b3a48c9b3aeb5d4a1d74806014a19b836f6d00032bb7112cd99442f4712e19c2ba70d2285b48d56de031b21b94dcdb8ad88e6d00032ba456e0474228966cca2179b885e4bc5c23a76d4031b21b94dadb8ad90c6d00032ba436deba5193675d6ba943ad14dc9b40300a50c0032bcd86c2dd5b0800652db9b9b61000c99732e66c200192b6d6e4d84003226d8dc5b0800640dadb8361000c7db536e6c20018eb696d4d840031a6d0df9d38004a2d9dbeba70005e5b337c74e0004bb646ece9c005206c2db0d383400cd99b5ae66c8dedb7b616eedd0500276da2fc1b00a50cdfdb4b686ce0033dba7,
0x1010e75ce0cb216a489d8196f2014003806440d82880055c1455912a2083f892b8319642d4939e0018395905125440c92b8001ea20b08ed2561cc4a2c50ea0b0762c46640a1750356fa43400632564025574ce5f0bdc28a8f2e8b5d9980f5103adb88541343982e0990e804c0aa860a6001572fa5eea3d14cab0e8cc807a881d6dc42a09a0461107314a13204c541b502adf9999d63e006c03b8006a0a464a651e818c15b3250c4dca937d0142c4788922849a8d9193122ba8005ea564025573f29a8be95c2f71b414495b3001ea2075b710a871cab13f294264098a836a055bf33042670d43137000025572fa600bdc28a299572c50f2204448986eb806b05314a866180000830098beac816b130b0de4000e90080340060e3ba0a1578fe058c480d80720625c3704e046d2d890f76d2c4c2436a000a2ef50952e2d28c78f93d0bb57601b00ed29c00e2000a2ef528c51c021a58a469670d3829c000a2c0328e010375a50a46947bd3829b000a2c0328c01036dc00966cc5b5271011461148eb6a018d90db0416d000157a8b994911231742ecfc9bf80f510584769001281c8760000a28991221e4448803ab7e6f200074b7a3f2900bb0040840085296f09e2cc068062746a40012c0a2eac913ae55e775d645e52010d7493d6de7007e95f6e2a40006322e88a12637d018485b2048030da82081c6d000028ad25ae5d5be0054707c8001062083f9c3b7903e021141e96f2003072b255e7607f1dc6f6010600664e85002c1f10000a9582b255e3fdbd0040a2858b10583e4015bc358000003072b255e760ee1041fcde40f8085dea240060e3b0770161036f031460005314000832b23b04107f02d6b035c3800500047c8f0ff394674020513aeae0d494c0018395aab255e765a601550c2bc4d95c6d0100108a16d23f9d3aea0001d1e83cf2eec6da631b31e3e5c00a419a754e2000bd436cdb290010d54f997700a0014898a,
0x129e2558700c242d90f308b30cb98000515bd358bab0a0bac280100110c1401f01d1eeda4ca36001ea20b0b0f61c4e03b0170506ddb500c242d911288b6fa9b1682e65d4001140752984a028e325bcc0d8c00f510a4c1d00b0d02e41907602e0a0dbb361223458c0d30384b4f308b1262dd952e6120e181f8b53544280227733a9c191042192320c99b2040795b68020020281b0e30222182803e03a3ddb482d0520602436a12cd987f3a704a5b0b596a0706d80629b4240d1b215b05eda175000bd6145572f666e3bc07a881fa8bcf5a2c6e210d74b1b01634d8d3670017af193002568a17e87466c03d441893846387793d6e2000a66322568a03a2276360554313759212ce8000600bf43a22363410d748e00c62040022455c8a10f4a7632055bf0e01e8cdd9b2861040ad101a400089028af655cb4d6f303452c60028000f4de0782d70cc9d4930042ae5340f80806c4e8005eb054758162b35627613832055e78db601f0104e9952004a0899733220125b4ae36812cd9938121070124348a16d21148eb6a000a2ef58515ec2654d81550c2081589209e60cd1ae22cabf408880508db8108a16d203d440eb188dc405b746e6dc9b816074e42541b6d000a2ef58515ec264bba700569c14db726e6dd1b816074e001459280a2bd8bb87460abe4a79265fa774fc8556360f03281550c2bc181420047e03e05b124dc0b03a70004a028af62ee1d17c94f24cb493818f1f2c698cb18692290af27000002145b62bd4a712405e23603d440eb6e2368c08020020dc651471841b46181550c208000515ec518a414a0e8c157ca2924c4a145ca753606d7ea9c53600070363622a08070966ccc441296c2d65a80615c6d0d905136b000ab97b2d89a05c1f9b8601ea20b08ed0e6250390ec00014404a1e4448991007570a06c03b96462000820ff1b57a8ee38403e021ccb973d889c0c9f106c38c002ae0a24a87fa023b448dc001f,
0x16d0003070992e6c5802aa12c8d5c591d90004195a2ba2080a54a347184e44b6b464a4a504b3662c0e9d658490d2285b484523ada8063643cedb820b680005d02892c802a29f924d558d55092ac142da58b2265ccbb01c18b3926e1b5800514264b8acb14a248b9acb5280092425232a328a38000a24b200a8a132935573b82e6e443389952e003192285a64a4a4b900ce1d077000c648a16992928ee3cfcb726e6dd06209b2b8da0402846dc085b816074e259b32ac0921a450b6908a475b5312000abcb92b15144b04a299518144ba38e02aa184102b12416c6186d18451dc7000562a2896299518144a31482941d17b30555ebe5149f93ba7e4010a509e1f04902b1040f08b0db01ea218283015e05543389000abd58a8a258a654605128c520a50745ecc157ca29244e38011f93ba0f03292332a3286106d1860015892c53214582af945248837b8912cd987f3a75d47fcb616b2d4105b400c6c8000b928a1285d04c3122986a40237b6249e8361e76dce080037a17e0782436a0018394528e8daabcb9ab012ae200296318a300780ad000419472b05643f816b820368d0e20001c0379b43811d6585b88000a28a4a8b056aa578e28ad60a6b0748060017a8041b7560aecee9057002916a2545a6ac400006010a354b1b76aadec8519b56e5340060e55eac87f28d3b6bb40d8075dae08c78f9700d54005ea010a40db2ec03601d763810017a86d1b370001148ada5400159b8586f2001bd27800183957ab0564ae0ed1046c0010568f042c5880002a560ac81310166ee61c0005000a58f698c156968f60000a38395812a55c48d8c00f510585870890ea0b0478b06d203187838218238e92cb3a6cdcb03a76fac29b218625ab99751075cac60088272fe001140752997ac28aae5bcd244b366528404518d50005c12124448c928ba176132c3c1985505823c582ea12cd98311e56da1802436a0be3ddb48000ea5c0ba176,
0x10018c8952ae5a64982605057000c148b42625941e84f0001396b2d35b849d4a8042ee501bd37b0a25d8cd295570e502c315724000048000125cd592af6267d9aca0521c6400d84e0d6895730053e8d512b06f70211011a033ae0ec7c36b018c59b23912c4858023132de089888072741442c315724000048000125cd592af3baae019b3700a0008f0ff394674020513aeae0d494c1eeda40611d49eda9b20f8076d3004b6b0005cc822b255e765ca177280de828a2703e021bd800c1cac9579da3b87614a8e952a07c0422823e7a400009c1c415c901f0103a54a91f3d2d804e9e56dabb404b7a0a20cc7bb69000024b9a8b564abc4ab916f6428cd96f3340030728b564abc7f1db5dabb5bd0bf6c0003072b251a4115c2b055ed18070f86d67c4062ca6c8002f524412890804af75a6b60b931012cd984d8f12b8da0c5849142da4518d5000911210095eeb4cb9099594625b88435d22f49520c59403d4431004cd1c598980f0d193309a32e52c928000e84b09504d954f4a5a3dc51ed5c0119528e0009612a2484a1dc347312dc421ae906a4a8a836701ea20fe89a1140003a4aa7a4888a314a51eb5da300f51019c250390e61a05c8320ec05c000095a6bdd7eafa5641d557002374364ac8ca04c00d570011403d92e86f0018c9b492a244806482d95c00254900209ae50e7a9229c0009612a2452400485155cde08f000c1c0b0ee10355a4f8aaaae30adb1c086f55a3e1b5a9c3fe105b431100e002f50932e2c489f15555c615b63810deab47c36b12cd987f3a75d45b0b596a082da14e31262201c005ea2e4260498942e87c5bc9f10004108338762a0095214214a13c3e05b1240ac4101550c30c368c2000a29573b90e8bd982a290a292001248246654651470004b14cabd770abc028851ea504bcb15506db43309e49e475b500401aa5000201370dac74a3003e021902af3c6db195200142da5282265ccc88b695c,
0x1046684081cc154528541b502aa189b8911a2db406316012d90208256d0ba8000092e6538fd1fc3fd20e58c86290bdc3a15055ce440bb916640a0dbb6a05e6d80636408209589b685d481c082bd196079cbb160120d44f8000125cca71fa3f87f826ad345288243b2608808c4d01b00e02c07a883fa1f82c88a290464aa15d6d80540ba8646871037b26120289b58537220bcadb6805089006364090da975000012260a72d3440b5e55bf772e03d440670941cc3407202aa18238e60ec0000494e5a688255af75f4f4dc880f5107f45d07e0b22283a01302a05d4300029cb5d7bafd5f41c1483d264cc4c468aa020c998c0000125ccfd1fc3fd20e44c864bae04038fa08808cd086f4ba00004c8990c8058c38100e3e8220233421bd2e9591b20400a08d13e00c0b03d09e3f0670b61d4480053910763e02b0463a2a00aa15d6d80b825890144dac1a8e602aa182382844810d749890940c01284105e56db400c62c091b204803c0e58c36a5d4a3d4722f37edc4000092e64a8a7b960041344403f05a0a4018646b2e491380101400004e0e254acd57ab55a6b6d6cad624ce449f1553f4e04038110de514898024869090d8000124b0952d35b6b649304b44e07c0439a020050938770b661ccd14c2ec0100685862a89c380b200a000f698c0040059480a2162344f8291661e00060e2084a959aaf56ab4d6b12609ad6408014374a2915000c647f101050252ca4dd01002897d94a1d004004c91310018c89512609a7f1011240a0b71ab86e12e06d1984409c08dab95a4de6e42f06c3cedb8638020022cc3c14315cae1aa0331ee2b0da08f160da54a8160140d4298561065489b8911a2db40aa86026150179b6086ba4c48170506ddb500c62c091b204104ac4c5c3685d4a3d4722f37edc4000092e64a8a7bd26300091f84d0a00f98c000013838952ae560b50930516a86e80801415449cb819f4340080087c0b60f401816,
0x10005cd7bafa29c7e8fe1fe9048a65aca60e8af4063643ce049b7041038da0000985c2b48baaba02aa182388a026264002f75f41d0a49cc02a1c94313712204c4caba2a4b1c17159630c99320e12fc2d8081cc1545c0cf87709e365be80a1e29a8989651a2db406316012d9020825626af5b402f56eba8000092e6538939fe09ab4d738b90642405136b018c5804b64090079b500f51019c2502f56e1cc3407602e0a1772ea5ce0000497329c49cff04d5a6acd5e9c11c25f85b26401402407a881fa8b8f5a2c6e2af4000092e6538939fe09ab4d598745cee90081cc40e4a807a88310e60e093c6e210d748bc72ec68489e4040df59310d13ed445a0d933e5c0bf0b62625943b84f5dcdb4480a26d60318b364090079b52ea6ce028048000125cca71273fc13569ab30e88815eb2664a3a97d067132b9d5ea2c6e20000497329c49cff04d5a721c3a149730054391a250c11c452ba2a482817ab7050bb82582e6fab9ce606a2602f8aca5d120289b580c62c025b20486d4ba8000092e6539d73b03f47f0ff04d5b6b7569c837ef219a8b1303c890128416d00318b0096c86ddb50000125ce67aee6260782436a04a6d806316012d90adb68000024b9cca56e03d440670941cc4a0630563b15b8000125cca71fa3f87f969c834532c50f4869585217baba00a7d4ed0f230adb0c510a33601006a19408274f209126edb42c3150008c50290e32095d4486e12e5d4c88333c423c290a701ea205d2084ba1f88c01550c12c480a26d6ba9b480c62cd902401e6d4e480481b00e3e82204e046684081cc11ac4dc88eb6e20000497329c7e8fe1fe9068a658c869585217b87456e2b47800523c010bb14c03e02148b847302fc2c3150000030710455eacef528e1b4a354c2b03b4a2402800512bb80060e2083f8eba9100aa44c52581feae8cf0046a2adc0002a20c4101328e51aa61581da3bae6007a8838e5589f81b00e3e82204e,
0x10b6548989923980a17702f56eba8000092e6538280742a0b4d5704d45321891b9915c50c01098046110598ac19e370371030000249612a24c53437af809a8a5d70df7304f8aaaa5232550aeb6c70201c0586f174164480a26d6ba80000929a1bc49b510385b58cb7d04e4402b1530005ce65a1e44929d6932500a7d4ed0f230adb0c510a33601006a19408274f20910e271cab13f6da1618a800462814871904aea2589825082da0ba991066788063166c82c0478521b81b84bb697240240d8070161102702313411c142ee5d40000497329a1c563b8100e02c2202313411c378ba01ea2075b710fc460e6074106158178154c80a1771a2414a182582e6fa07020b682a6adc480a26d60318b36458e0f42792f16844c6c80302cc947e00a012ba8000092e65382812757a03d442930e61a05c8320ec05c142ee6a224468b6d6260782436a4022414100e6fa09cd8abd11e2c1b495356edad750000125cca71275a4b596c09558e10d7493d2783f5b8b26014024e60285dcb1d8d2e705eadd75367000024b994e24ec0157228568bf43a35101ea20e0800c6453893a28290530a515064c0554307129404c2e0005eec003a14b5ce40c370dc0a423c58369018c5804b64082095b438100e02c378ba23054421ae945c05543046632621b8b6705eadd750000125cd57228568bf43a22229ab1c0d80701640c4b86e1b81482702313411c07a881d6dc42e1cc0e820c0aa64050bb8d120a05ca182305605eadd750000125cca72d25acb617c22957a03d441960e61a00b8721d800004afa29cb591021e0ea991888071f4088e581002832c0f0486d4031b215d2a84692536c2602d0cb00f5101cc340170e4990762c71c25f85b2bd05e0a1772ea2f62f42b37d574c58131952a6b9d5b8ea240028048000125cca71273fc135929a004a105b400c62c025b21b94de5697536e0200501b9cb2cc03d440eb6e2170e607410605543046,
0x124cb4957ad809ac9c0801434072c1131146608cbdb275beaf88a0036b8ce1bb0000138c89505024cb5d692af56ab616d28e7303ccbe88802005103a062b08a4010012880b497800c644a8281265ae7e95aad851c12d9c0435d23ac9e93c3803f5b8b9a6ce000049732541403a25d3980bd5b8285dcba807a8872ce612eb38000024b992a0a01d0a839a01ea209e1886e2000a7074290518a52257322f189b19086ba431950000024b9a1e45129e552246b210d7493d2787007eb7101ea21638000125cca721e290518a52280e2cc822023254e04038d30de98c21ae966420c1d8f82301f8480a26d62f189825082da006316012d90688915cedb4298285dc055430130b80bd5baea5167adb8b67000024b992a0a01d0a5a5d08808c4c1b04ba67cb81274343d9c08070221bca291305c0080087c0b60f40181606ed65c90096261581aabd72c00004973254142554a755ead656a29664cc95eb960763e1b5a81290550aeb6c64a10d748bc62609420b6872214c142ee44441c969865cc0318b0096c834448871150db431881106055430130e80bd5baea6ce000049732541403a14767006c038d346a6408733809c08c950000132aa59a25722138118983602359497043406c0381127c554fd21b3a26408724643c690010010f816c1e80302c0ddacb9206a00004e0e254140934aa55ead559caf966b4d14b321541dc3e0100289712fa1d2a46d4e395627e24468b6d452008008c72862b92d1af15833c6e06e12e06c0380b08813811b320500d4478b06d2df40c10d722bb95c00a6260782436a018c5804b646a2c95b39886e211817ab75d4055432c757ae58000092e64a8280742a0535cc0ac15c31c678dc0dc25c0d807016e6027023130008008b30f0e644fab804e19192abd72c23c58369632621b8b1303c121b500c62c025b23516ce11817ab75d4055432c7000024b992a0a01d0a814d5ace45c898706e42c93877,
0x1086ba55e801014134e59180fc2405136b178c4c128416d00318b0096c834448ae76da14c0aa8602617017ab75167adb880f510e593a08a14ed9c0baaa050bb9750000125cc951507a0b70010b40520d44408707e0b80012c254144944aa95a8a55e81b00e02c220970dc3702702313400004bd07a45353a06b5b87d80201962a00006a74280e0d8981e090da9c90331eeda4f312d440690499050040040504d1680b414835396d65b38461cce657300c6c8d4407a883980bd5b87602a9758b00972c1a143047050bb9750000125cc951507a0f4d550900642e407a880e629c5136b018d905808f058da575000012260a71507a05283aa5d018c5804b6416023c160756d22884803217203d4435e72c1cc3407602e0a17725d5d4dac000092e64a8281cb5b87d8359e625a4e1553775cc0100cb1501a9d0a0005000e48f698c6b6cb0e5ae857a990142ee72c3f4afb710ce12817ab703c121b512405823c582ea4ba0cc7bb69018c5804b64082095ae368000024b992a0a0545af31100e044111223b8008008502242ac16930006440ac0cb0000271912a0a04996bad2560ac96aa03396c44038fa04472cbd810028818980032204bc16802002ca4282be6ec00004e32254140932d75a4b54fe202658c44038fa04472cbd810028af089003220305bb0000138c8282d25aa7f1013ac57c5f50427253aaf95513825a619731c3426e612511a2a8575b6010028818ac37611000994b5b6580041d8f805a4bd320285dc3f4afb7100605993ae857ae583384a05eadce3032120289b580c62c025b204803cc4db52ea4ba00004973254140a8aaf6b8008008844520031912a0a0498911fd6b6c4403811044489ad9a0004220be8f30000249612a24cb4957ab55b012c91203658b554f01b00e3e99635e20a00800b2902005000009c644a8281263f4b786e04b2447f86f1fc404af994abe228680bd802002220438e40018c895050,
0x112400004ad22541458987301ea215501550c00004a1e29c540a414a5ee1b8382ee6b26fcafa2b45adc4002fa43eb71ac8285dcba8df95f4568b5b8a40000024b9ac820809420b68018c59b204803cd71b51110acc4d9902f56e0a1772ea37c0400a1bd3d46f0dd80a012b70000092e68792000f51072c5c04758e1f88c02e07e2d41d8f8120289b59cc290a04aa15d02ae15641d119c518791856d80318b364090079b535e2a00c53e2406b86f80801437a7a8de1bb014025990285dcb714304605eadd750000125cd0f4a6626cc01a0e21a20a04e9e56da13811b335dc23c58369018c59b20416d00bd5baea1e2248a10256260a4649be020050de9ea3786ec050095b800004973564d701a8291924adae0000a24ad14a276bc9f1200311780009585145289d59b5c018c59b204803c0e40bb6a0820941804a312dc421ae9534a654c00f510358e118e1de72cdf0100286f4f51bc37602858b680005cd7bafa25687914332086ba58293d2787007eb710001450f15139610d74b053964f49e1c01fa57db8b83000024b992a5b82181f3546260782436a0663dc560cf11e2c1b480c6c8d440a9006b8a196380f510d798b00101402417ab709acc9ac8285dcba9cb075112b70e58000125cc95150706690499050042d01682906a14d1110725a6197300c6c834448871150db5752aa000260962f75f44a82892843c8a4a3b5e0ec05db380f510a31b88005f4538a814829487dac81e626380230435d2a3517371090da806316012d91a881520003d442aa05eadd752866bcd703a889000024b994e2a0f451421e664d64418746641d44482f56e14c142ee5d40000497329cf451421e4481c5af18625a889c8853050bb883ae6018c5804b641a2244388a85540bd5bae85d4db4000092e6538a814829487912b5c0e603d44399000024a7150290529129465d0054762860261d0002f743c1c0a3aaa08808c9538100e34c37a63,
0x160535c488915d40026a30150cd15750006013552fb425d4002692ff2a8551750005fd34d2e3415d4002682fd120241750005f9344140285d4002672fb4b4cf9750005f533c4788f5d4002662f93a6cf5750005f1334e39d35d4002652f705e0bd750005ed32c218435d20011122043c8911322812c259b30002d45c8b61762dc5d0b800f01ea200014a2a0520a714c28c030063640002604a09202a055430000dc1c03a1bb15c50cdd8f4310dc46d80344e005cb1bc02c028030203c8244389c72ac4fc0d80708813811b6d6b8c40151856d822d12ae60a62680e9e211e1493a04702a1cd433516d27c40580c594238861d35d4b21b2000012be8a82f794eb4c4a14d3d400c9896507a13c002d309cb7028127378d185e0435d20d5c88632a0e48e69710200512e25f43ad6d2d1af006b851380172ce0c0500001287a53ad3c1cb65122db954a356a2dc0a0488931bb020050df1bd3d46f0dd800c6414095b9600431c570b30f000d13800012b4d6cadb09c4b146ad40a04896b126254e44570c70040043e2b8284d64be014000b4f1928d5a81409112655ce0d011781920a41a8d604e5f00204201aa50000b572407c0432028c339950c816e24d910060164108880247e1344305007c21c1f8000125416994d5b2b6d6fcaa51cb5028b5c0040046b00a00c1344305007c21c1fb106b836c948435d20ad7428d6e25402981d3c47c4062ca218cc8471d3016b21b20b011e1493a04701ea203a0835dcb70232ea6d200004afa29c540a414a5ef29999b330b6d640a0272f8000a814d51ab4d1422755cb502835c0202a92e1af24e5c0cf8770060f40028d5a6139022ae5a8141d53593dcae194b5b50a008fc14209e1f00015029ab4d1422755c140913ab66607020b683e2b20063302a674d75364000025222f7bd42516933212cd984d95c6d02556418b092285b48a308a475b50000129117ba4c132cc0011f809a13c3e05b,
0x103a570e985214e080f1a860e22a00922602ab402d125554b70061ea6663f96508e2180bd64000012be8a71502905297bad3128ba8270231301e01a8ee0ce1d00d80702240c4b86e18e008650262862b801a27002e58de0a0000025699479558c96cadb5a8b71700503e203cb516b2c05b1378383e205400172130250ba0fe1fce9d750001305dcb016074e001269775eabd5d38004965dda2b8d74e0004c17549ad09c63a700092cbab41716e9c002492eabd17a3a7000914baaf35e6e9c002432eacf9c53a700091cb9b3d70ee9c002472e2bc9793a700090cb8af15e2e9c002432de3ac75b710005443a22927a4f5b880044e5449e13c6e200112951380701b88004465447e8fd6e2001109512be57db880043e544c49896e20011394f0e8a3d47b71000894a7a8e51cdc40022329e8bd17b71000884a79bf37edc40021f29e620c43710005351287451aa35b88004465351722e6e20011094d518a31b880043e53545a8b6e20003a2232967acf5b71000884a5a2d45adc40021f2968b1163710001d1109494568adb880043e525422846dc002000993726e5b700012b364f39e76dc0004ac015ccd95b700012736600a2644cb98003ff132798f32e60002566b3fe30c619730009ac24d12a255cc001ff093506a0db68007f8264688d16da0004acd53ca795b680012aff4f21e46da00049cd57fa78cf1b6c000fec4cae96c6db0000959a4fe8ae95d6d80026909330a615b60007f424cdc1b86d6001fc899504a09b580012afe2680a2144dac004d01263e07c36b000fe04991d23ada8003f61326dcdbb6a00025667848090da8000957ee8911236a00133dfb893142285b48007e8264580b06d20004accd1ee3ddb480012afd4f11e26d200049ccd7ea570ae368000fcc4c9b636cda0004ca7e4254ad95b6d000265093082105b40007e424d37a6f5d40026c3055a0d2175000609365442d05d40026b30325a4b575000,
0x10a0b6c92b2b68c2f07309a046111c90fb39a9f8b28203c80400a32b6ba3f07517219e3703710370201c0586f174164140a201c44c6c802006099a380103474c7b800012be8271753f4b804a94d25489d5786f0a0b7c91296250491b234700209c829223b8098018a043c001692e025414145adf76cba9800816660740785f3c4181121605942388602f590188f234a044c440380b0187a96e1d31eeba8000095f4538a8148294bdd69b0b00a001c90851ea504bc9933641984f0c900810806a152de07c0432028c338c80d66543205b893644018821110040040d04d0a00f8168295aa089888125cca54be018448080f208b30c24473aa921ca780380b3de9c46db66376d20e98f70e600004afa29c541102d312a5356a175600971401d12ba0a8000952ea1bd14ada320d1c00b9604e414638ae04c00d0f19014000169a8b5a8b809328d52cb7c282d5004c2dcb02748c1f1b2994000b4d4584e5c04994b05076e6400da35320000700da6dca78018781301f53a11328a00800b960341f1b2822622651800125ccb554f01b12ed914a97c030890101e401c288140591741bdc080701640c370dc000024a82d312a5356a1750def41b30ca04c00c1e802002e5813922000b4d4584e5c049828122754d940182668e0f42d802002e5813a4720a0016984e5c04994b85076cc000f8085727598001b00e40c4b86e4ee64cd90203c805490b5129a55c0204201aa50000b5724ca86403e16e24db18d6644018059042220080081a09a2204383f000024a82d329ab50ba9260dea316c8516c8245101a4614000ba86f0a28a56f36356c55c021ab5280000f808640ca991000c1c4114602c55cac55a2b6574d713a05208e00004afa5f053438b480a429d5500043cbdd7c1473d4014428f5190504bc9933641984f0c90520d4778040849d8a30ce5280005a8b712622d41b921620080084d10c1401f08707e7c42981a01c474151b8,
0x114612458015552adc20af25d400004a449945d0bb32602a880ad81c082002674ca5a45d58000f08a6dc5190131605554ab708200004a449945d9231745d4d28ff95b07003c2f9e20c0890311e40005ca651762e825554ba01a8008008ef1dcc988100a018a304b300590b7175129552ce821aa50000257d14e2a0520a52afc1c40558a28616e846a0020023bc773262040280622e0005c8a71502905292560e45089911b0062201c6982265e00004ca644aba9d10d4590008008ef1dc7048100a5d0258318811e8c00000095f4538a814829492b071015628a253aa962201c058221b4605751bb104a953210d11edf4052a92e42047a000012be8a715029052b071015628a253a27600e8cc6002002c6c773262040280600029c540a414ac1c405142270e81bca62ea19e29c0630003856c0e9e23a63dcdd8824c80611201544023c2084354a9847a000012be8a715029052a53ca92eaaa48686a36e254004ce2ea2651000523c590d63394403fce519d008034d510a6988a45e0e613408c2729e00e439548e712261845b685748d5898d6376d2132018448258318810b0c55c900000c02c063195d07a8e98f702acc04726f038df4139102a60bc2b30b5b8ccc000095f4538a8148294bdd528046cc145b205862a000002afc1c41147ab23b08a402a3d3eea88d7128008d99a60cc1ec234d80b30200514900e1440a02c8ba0dee049f15554a4652e15d054cac0c22439e4c8018261948a5ae8a0328ba98982262201c05b760340342c3157240007d800012be9691755c0254a692a44eabc379285beda0330c06b00008310456476016b6603e021019d7334954bb00055f839c32b23b0a3c14b64020051d29ba514211150002a08a31914d44e1bc2812946a0a02c8ba0dee040380b46a439b20a201c44c6c802006099a380103400004afa09c5d4fd2e012a5349522755e1bc282df2444909435d0061e059a1b486000272d6,
0x1462104000099945d52b8031c822060850000138282d55b04950d8032fc2d860886000138282d55b449cf88031c821c9782d000138282d75b048cc531b22a1508211112ca654c29a5f0030e118e1ac72cf88020021354a816034080f205007c074f102d0520611221b5b862817b0002a88047841000026651755f48c5998b507ec44210c81922dc49b63376209c28636bc204158b100400426a9502c0dc101e40a00f80e9e205a0a40c2240000257b17543cb4c4a85145286c1c8174c8688171bb62220815a3150c794f8adc66e0148f0ff394674020513544282c3150000a05100e1ec331a6229570e486914411a6c194b5b004005cb07c6ca0899782d0061e17f01d3c40497329502c068101e4030890000095ec5d57d2d312a140c509663457ce013c4368156e18a72000004e325f4b4d8014655e4a416901562bf51423161663403011000027192fa55e4a480ab1450520a715043686d4700043cc017ea280e853d0280c0d005d4987b0e600004afa28c0b5141480ea628428ad00a6288519b0080350ca040b0c540023140a4394f257512d18e6a7e4885589fb830b64881132f2ea644b8a7b006280570c70dc25d948847240180d80702211027023130574598000138c969ad45b8b809305075cbf84b22f37ea3c0021e600bf51422429e1d10dafe14061c13347004005cb000c64b4d701260a04909415d0060a41682668e0497321b484008008ef1dca540b018448080f210267219c3a01a0545752e1192906ec290a73a63dc760000125d50f2d312a51cf8b3316a0fc210c807c324148b712622cc30911ce41c58abd002134f8837320074f10203c8049730310308902bb11000024baad312a51c37a29672014428f01ea1984f00401aa50003920000255a02c562acd5d60e6660a02582e1440380017512a1bd14ad862200cf603d0b6000272d33f413091afe5fcc440036365e6dc3f960000be8bbaea01e35507a68,
0x16660e8c10574360658a80006060415b2c6b6174f092c3bc414012714620e5c91f00060590980101400004af60a04a97e2fe6048a49406f7a6f756bad529eac7072770ae4510431f4b6448b43621c25f85b02265eca8080141f8480c103a6660658ab920000c0c082b57c3a8050860ba784961de48a00004af60a0bf17f3024521bd6a94f56613558e0e40449d389d91640e8c1057314058050042ee5000689e0cc014001ed3180002812a5f88a437ad729eacd58e0e20880891a31004218280c105a4bc0012a2584a16bad509684c0d8070168dcc8a362eaaac000097b2f74a69f600a001c923d3ee43c2f1f65baccceb03938600004afc6048a437bd37baac70720309a53cf812c366738f085d000c091486f406134a7abb3864b0d99ce3c2175999d6032c55c9000060154200390f20180880c27a368c09bb1040acee122044cbc01816386ca4420370000257b05028c520a50745f6be57e2fe602c0982a292527bc2b9141e66081d0005f88a50184d0de53d5a9d618ed700cb1572400069030074130b41340ba3a13d9710aa4580613d1b4089978af3761941e2770000257b1462905283a2fb5f2bf17f301604c151492940612ce1983346870fd9d63e06ec8b85746206c0381138684ca212f0629909e8d21564b8f7a711b0304000095ec518a414a0e8bed7e2fe602c0982a2925280c25ad54eeccc1d04c032c55c90000600e46805d1d00306d02265e2bcdd8e50000257b1462905283a2fb5f8c08a860e5632a9322b94ee41972004032c5406a940003ccbe8a672407c043202d04d19505d1d0c886903015e0309e8de4e4a7426061504054f3ad044ac99358914ae10cdd983346870fd9d63e000004af628c520a50745fcc05813054524a50184b562b606fa3103601c089f03ac7ed0e2b01a270d0994425e7bd388d818200cee122044cbc789b6004005cb1f1330ba50d9c81606280b01a2421a8db96e5040542425a,
0x1664238219f001679d200000133650f2242a05356b126450a4d9490b13e7b80195d656190002d35b6b831915029ab589322844e1282826412c3f4af9892784f4000744485451f80c61a4d9a8800012518a414a126c056e14e0de7bc3681244c0547f2c825e79d680c33767bc4b22f37e6214728f00002582adc0e853d033576b60b57f1283003281300344e005cb0370546e00711d37807137ae13160902f2230da0491316502a3f96412f3ceb400000960ab70a7a290e27bceda712084440e26f28c338151b81900102100d5280005a8b712622d4180247e1344305007c21c1f80e23a0547f2c825ee48000091298395ead40a262ce995c03a6d0560001265d5148715aa594a9aca218b219808e0867c0000091324bcdd983346b88b29091a22081589209ebf41132f09a200dc821018dd0e5b676e64bdb91ef6e0bd4178c401e114db8690922c0c597e56e95c000099947c0fb1362123448d88037203c229b70d21245818b2fcadd2b9bb15e3681132f05e1cc000099945349780a162e5897800994024280993deaa4b00fe0005ca651741305f808014196ccd973240109fc36a230bc76d38968268818ac0033bc41401001258885ada9331405818a644ee3849a804032c541800d5280001d04c0ba3a1c90240183681132f15e15c8bb7606e0ac411bb3e04f4f782f6e4dcdba07f0421854109c5d2424688a93cc200dc8c46e0bd40784536eadc3484916095cc58000133282812a1324bc0197e16c4bc5a0000a01396d2d724ea4c011f14360002812a09c4b0942da5b04896aa8900a0006298c1564b8018e410e0903309e0723401898a0040041b9f14366c41e1160aa0002812a5f6be5149280e2b696c14f20809d5827703601c9d2373228d8ba99e03ec8d9032a64400004e0e55cad15b2ba8daac538a770f20c47283c0ca154200240187d89b11b0000257b050254518a414a5f6be57e2fe602c0982a292a04a0379f0,
0x125e1212d0bd12c9990620e000024baa1e448beca6871968af4379bb6a25946b073018654378433e0a4c821113162c4010010341344408707e0388e9ef4800713782a370049130151fcb20979e75a088c0000928c520a530521c595029880503e0dd8130a86106f8005eec1449975600af5572d529e1bcb2a055b8a4c140f837646c2f1282345a12f27d3f45549f32929c60152a5a1420603c098046110ca8433e0970c2ad5044cbc371030368d08729e00e045a38ca04c00c0b227002e580d00e23a9000e26f0546e0092263881bd4e88b5060547f2c825e79d68000012518a414a60a1411184a0ce8fce00005eeb4ca899512c8b9462e84ce1b511aab246bb94580c38c165321955264a06615928ad1c65010028a493914704c73ca72c130000c0b227002e58050066204312033211c10cf803419a0a8dc01244c3f9640281f0054979e75a00000494629052982850520a751fb990640305d00028c520a52fd520539eaa642a48189b9bb236179029880640e8140f802a4bcf3ad000002582b00578ad4a79950063385b0a004c6541e84f000b4d6dae024e900670b60546e0de016034080f1a645a05a08d25c30a0c01d0320503e06f98401819c0e26f02a3f96412f3caa18250433e01cd20000012518a414a60ac054993e2aa7e93ea5e0546e1c08070221bca2959198ca4a718001c475a380119409809226570e58050362f4071378151fcb20979e73de00004cd956cab95a2bc24c9900d8070221109f95648813811898004005cb0270c82cc3c1920000266c9260a0135da2d63ec0080080a06c5e8fe21f0248982688810e0fc0711d02a3f96412f3ce00004cd9578498289ef3ecb90d1a230da049132935a0d9d4a81603406050a5a54a10cf801c4de6ecf780c47ee65030203c60547f2c825e79543000012518a414a60ac043a2400041344403f05a0a53201244c2591728c44e0046b0270c80a8dc0151fc4bd8810c,
0x10cc9d49301f2de08997a15374329c901025073ca703902e968240040f6034c60080aa0b0e98f76440181804a0867c1ba81450aa90990125cc1cc0000929e256f51fa0eaaf4953b909671007292014711c2005000e488f13b0f6018cf2094b0049730a20500c81d1aa2141cc0000929e256f507525524100922052764dd01f33c76ca6ab52ae000ef2bd5627594c027318010ec8b213c1980002a058acd5a0ff2ac07c0439b24c9d40207b1c6278330050007b4c603902e9682432a0aa0b0e98f70ba4e048986116878ca322048000ba94f2082543aaae25412d01201246329a38ca0004b0951287704fc0d84427e5592227e39a138118983602359488404e00c881dc24408997800012b596e0e05a4acd5c8502525547693c47e7000014f2a24dc1c34a044cbc0785f3c4181121600c47907f2c825e000049740e6ae897a4d2384383384a08695c0607346400004946290528a71750de0400a1ee006059139ba5142111522326e2591728c3f40058833e664bcc05ac81ac554151b80302843795a21cbb9b3b5102a4bc2425a54a10d2b81a0188fdcc800012518a414a29c5d43a2320fa8a5c934c1f6330550771a04ac46810028c60ac8d96206956389f0061901e84f664238219f00161212d0fc1d448000009c64beca68715ac89c2812726ebb41132f6f4035b00aa2e46d0468100286843ea740a474cae01d15c50c938770b642c4f98766a4dd431e30404c4c900265600cfd06444e0040d02a370e487d8000125d4a6ad3126b6438ad625489c94126446008268b619c2204383f000024962d95b64a8289fa3f887d5e80109a4f85e87d1a00c42bb1034acc8470433e002c2425a58e00004e325f65356d8715ad2d15e2292aa1e04c15d65600c50227002e59200000138c969ad95b6b597028f0a04f8c01281a8d046f85a21c1d04c85c1b40899780302c89c00b9646462c03165620cf963a40664bcc21a570160a8dc015,
0x102a4bc2687312c8bcdf98851ca3c250300867c02c3150f4578000240000258214f5acabc038ca68c2e023a5a09069c1a1c47240912587150c7946e8523a63dcdd8460ac73c4b22f37e6214728f0940c0219f028400004b0429eb584a84d0ac20cdd8130a810cf809645e6fcc428e51e4702f3750288501a1320060989f80172c09c320ca09a044e20125cc1cc0000960853d6b09555c508a109262600004aae5a4144650b76549c071b220481ec1c8174b41202a82c3a63dc49b49056380769cf01600800827022a54320203c81401f01d3c41cc168293740000494f5ac256f5aae5a61340280010a3d42a82c3a63dca097920c781431e50cc2781c8174b41200207b01a854b7af65e86f401001014a54320203c81401f01d3c41cc168296940899790051c134dd39200c0c0250433e073c65000012c10a7ad612b7a8e20785fc074f10125ccae1cb027378190101e40e600004ad612ab4d570503741e17f0125ccae1cb0273880900e9e252a190101e40e62e023a5a090374291d31ee6ec0985437410cf800001253d6b0955a61d0e78c807cd5000009c1cb596a12655cac9580513886b55d9f700a001778044f086502000c1c410162bc5703f8ed98c5da08997b7a01ad806e8523a63dc5c0474b41212587150c794dd98c12c8bcdfb6751ca3dc9024000024a7ad612ab4c3a2af3745109f2fe03a788ae837024b994a8203c8cac3215562264039800012b584aad3452abc3798c0020088211109a2d86708810e0fc0d07300002569aaf5b2b6c289555da08997b7a01ad802a0831ba148e98f717011d2d0484961c5431e53761182b09645e6fcc428e51e10cf81557240180000960853d6b095bd4b4865142060128219f0124c4c6505e23800004b0429eb584adea5a41d4aa80304c049731c46ec4fc00b9604e440aa8203c81cc0383902e968241063c0a18f280001253d6b095bd4b483aabd0a0328028006f03c16b94d,
0x10389bc0711d0546e04b22f37e6214728f1be6b8c88042de2ec2c8281f05a47389144a0342c3157240001204d4b42840a92f448060d084a06040c8706f0e610cf8000012518a414a2d05080393a2ea678ed85e23807c041262f04ec028c513c0114a05d270245129561c60658ab92000ab80e26f0740c8140f809a9685081525e8900c1a10e604c2a0433e0c8812000012c10a7aae2060d4299bb12c8bcdfb6751ca3c0014f5aebe83707409a0f427ab872c00cee2f41b4089978546240d0d382309c06c8189733c5d4a12ff0dc328138640389bcc581d2b874c160554e25a08d25c30a1cced85e2380100cb1537a0354a0000740c8140f80ba4e048a2502a4bc26a8f12c8bcdf98851c711c90240000258214f5ac6857b1a113e2603c000490890822d62997a8b828f3b8134ee3830b613dac97c028003192d355cb502828d194044ae827480cac5000719400004ad65a6b656daae5a8141701cf3f887cfd00106e3280711d0546e0b28bd2b4c05a83240106b40201962a034d7191000e48120df0b46ec098540867c0768e037a0ac0e26f02a4bc268730000258214f5ac8a4e20970dc31c572b872c5752032b0361102702327c09c50000012b5969ad95b6ab96a2e01c01406506e12e06c0384409c08c9f0c715c59401a27002e58ae8274802f4ad1bb3741618ab920000904b22f37e6214728f0940c1958642aac4136b324dca20219f00683296402a3700549784d0e600004b0429eb59579bd2506000181644e005cb00e23aca44215d06e9000e26f0546e0398bd27237cd71910085bc00392176164140f82d239c48a2501a0900000960853c498260a04911486f3740151e9f75440008310472864402aa12c86b059070000418822b55760b4b781b46e6451b0001c0dc0a10053ea769539194b8614b21ac2d239c48a251641c05d8590503e00200d4f4c90042141be4e4dd95a17a4f8138641c45540e26f01c474151b8,
0x10005d9232442e98384c81b49cab0dc9b601e35486316146239b91013a45cc0a84821a0a41680274c3bc7710204470433874088df40506e036000a3870124b4d1406f61e0e0031a52e80a0191673a8a1db90150909680b87609c000a38701245d30786e6fe38c1b212068018d308f0f21d908a5c232520ddb7236c5f804843554d9c001470e05d30787409c6ec098740865ccc2125510b48001470e0b4d70a4d088574810670e8e3c138a000051d69a280a0499700220520b4010011de0611215d024b980a9b61e2704810670e8e3c0d00028e24969a282ea06c0a92f0909696e0f80500c8b3b6755410cf80222d006c3780001208caea40024899681fa0020388e82a3703bc810ee06206050a5a1a01d952a060b4494101e350c1c4542e30867c03381c4de054978f73a6148538740341ccb401b0de0000487104462c589fc43e049132d00b452cb298e396a10fd0010340388e82a370054978484b4730399bb026264219f02064380000929206c370970368cc2204e0464f9c880e23a004b2b900b64881132f2bacac0b0181429000e26f0546e00922602a4bc2425a398b402d14b37604c4c8433e040dcb01a0e6000049490a04392e92f37e57c390750de000049490ea40c0a92f0909680b86830a9708d14937604c2e0433e0168cb903000024a586f31a438fb13104078d432e70867c0c21970ce1709f8260060591380172c068aa86f01c4752001c4de0a8dc01244c054979e75a01cc00009296c14819ef3160d871a4039e4380e26f01c474151b82ca40cdd8130b810cf818432e0491301525e79d68073000024a5b0555c1bdcb92f0de8b41a8180e60000494b5a68a56b90e04c4fcc68033f40591380138419c2e01a01c4752001c4de0a8dc01244c054979e70e60000494b9b2ab9141033c6054979e75a0a19738433e0081031030601704a22f0e60000494b29e1bc9c8bd6ca089978160342d9219925461f0dd155,
0x1158549080f702a555b90112061bc001470e0248281292ba5b9410ec0005daf52d9132554dd8cf14e74c7b8170ec9682400028e1c2548952a403c229b762c01834849160b2d4e02365e000bb5ea2e82647601b6e49a19db0011e1e43b0435544f80301102a3dce98cf15829cdd8ec4140b8771fe2ce09cd880028e1c0491295aab608184b05c3d8660032f6681948840502881d87018cbb1c00230d6618488e720e3a5bd91f6f4034338333c40791209d3c81b1730252b6054bf01b6e48452e1192906998008f0f21d821aaa27c018089bb1d89801e0ee24829c1397c00051c380920a04a56a06f31e3e55a2b3564b585215e69c5080392304c00c1e8a553808d9781112e4bcc810e622074f10125cc22cc30911ce41cdd8ec1e80ad4a81606e1bc0c2240407900a9b61e240c001470e02496993e00a2147a9412f264c022940003a40f808640ca8640b76442c4821112ac9d8a30ce1922d4013093644881f83e48a4144982d05200169a295b2b6d6a2d65b8b7c1605125ed54af0d848ebb00882314c001d83ad76c4a49135519a3601f247126bb008abd0840c42b8230e600486037000b4d14ad95a8b59702df24c0b4873820002603c37a01a018b89af11a27c550770062801e8a553808d978116522104b8005a78c96a2d65c04981685021800c570c738a2b41e8a508825c5e93924ab40f39bc02c548da8a850c794398010142b0678a73a63dc1704b0502881d87018cbb1c007a0461acc30911ce41c74b7b23ede8068670667880f22413a790362e604a56c0a97e086aa80db724229708c94834c23c3c8760dc6ec760f40561bc001470e02496997420600c5002627e005cb03d0f8574002d3c64b802812625025c0104214c2181f08810e0fc0012c5a80b548ad90a21ccc6366000e51bd17a6c000307173560ac95c2bc55e41033b605dade93c07a53808d97800c1cac1592b855ea2c2224e5966d80784536ec5851901,
0x15d808c005ea51aa403a12228a37860803362c9dcb246498030180a7000520a56320a0b496aad824c4a5e73da7a85415784e17c5b94109009859c4a87402a795430711501387780028e29c0784536e0240d8a36864053489009859c1c0ec6e4054f2a860e22a0270ef00051cba0740ec018941801541dc0181607a2954e02365e0459488412e0dc9780e03a080f19a444441c48a2548015841874086104e8a81290970c28122060887f0e923aa0d132d00b4494ae1d30a429cdb26f3caa18388a809c3b8001471263bd2d0a103014c1a8000e224cbaa295ae0884383f01c088010011dee3d2001c0546e0091022480740d0fe1d247541a265a01689295c3a6148539b64de79543071150138001471268a0770020021087710221c0384592405a0a48602703a0494a864038080f18fe1d247541a265a01689295c3a6148539b64de79543071150138001471260b56b1035d8318383800f408c19b932de0001d86b0ec02436025000fcdfcbff800fd0b98e90085e8d71910b0c54378000018395e2af0581d80f8081d28a08f9e9001838161050de8e90b96f000ad55d906566a3c1686e6ce0c8b38281f0aa821841206000a387009c3a4210023f02942204f0f816c4906e6f647dbd00d0ce1380b8764b40ccf101e448274f206c5cc094adaa96e4c00240433d4980a91d31ee4f80a86f00051c380922064848186e00051c380921321bd44b9600209cae9985d26288813e0d46dcb72823902c0818150de000a38701241403703801e114dbb160dc1a4248b01d8dc8001470e02484c9742060400a0cc412c19ad2bf1ec0b8a71320060989f80172c5745e8965928309c9255a079d9a3035b66d4542863ca544258281440ec380c65d8e003d0230d6618488e720e3a5bd91f6f40343384e0667880f22413a790362e604a56d54b7260010cf52602a474c7b9bb02e1d92d0486ec09c8813e00051c380920a025437b7d0140180e9e2,
0x112c3f4af9893804f0002282a2440ef9fd27a4400014a5af8c8282d25aab616d2dd5bcb857daf65f2bf180b02290c15148ef4162ec9982e1da030b329c046cbc08a8972c004c517f22a29cdd9251de000a414a5af8c8282d25aab616d2dd5bcb857daf65f2bf180b0260a8a4a81103220011e2a84f243d6127f21c3487997d580b8065958006390530ba01840994b77512e580098a2fe4408d8790804d8538002905296be320a0b496aad85b4b756f2e15f6be57e301604c15149500de4943a0111b03045317d1e600ceb0bb000138282d55b0bf094a034521bdea94f2046440023c3f68713c90f0bc4386903a20c0e43a0d818200ce1b296ee5a48100c20604453a8972c004c517f000520a52d7c64141692d55b0b696eade6048a4a806f7baf4de8bd97a84415699c3540146b9d900841c0006f2acb640060e568ae559a91058438028c513c504bc80020cae5599041fc09c838741b6378005ea7a2f50a69032ecc5437800008034031a9150002f502c55e3b98e29c046cbc0fb1d3345312a800bd517c543271dc00c541033e2ca5bba8972c004c517f000520a52d7c64141692d55b0b696eade2a0f75ea3da2045dcf98d81822ac97003362c9cdf019472a7011b2f022408001482958c8282d25aab6093129406541eebd47b40b48180c0bc43cc896653808d9784e032c540000602229c001482958c8282d25aab60931292a0f75ea3da05a410810050008e54e02365e0451c1f20323fd910d21dcca5bb84e3e2a25cb0013145fc5784c27ab94740002905296be320a0b496aad85b4b756f2f65f8c09148711de2adae06f1a41d0088a61e6451942df39c6cc891221c8778018a8000520a52d709c1416aad85b4b756f129406f69ea15055c0b07700510a3d45592e2825e5602e0008a500005d0de558068d21965601d00c1bc1d0088d818229c00148294b5d6aadd25280ded3d42a00b0258a83aae04039e814833569ab1,
0x10188fdcc8a70861040a92844806000148294b5cba85029c1d09f13e568000dc4482a600c0b1ee6522101e8a553808d978110018c9699500a0535142272525096b14200e29011a1469e002f5449530520c7ab3564000dc1b68904f9c100013411dbd00d00c5c8da0bc0a62591728c1dc02d8ca8d044b70419bb0264f09680c32a10c2081c4de520140f81228952d0a103074cae0203c6054941e203aa189f0a7000520a52d72eab54a91030160b0190005fabe0a687525a014428f01ea154160045280002e9380de558068240f60e40b83a0644b4002d75fac0d7d2f8602b70a794834660c2689645e6fdb3a8e51e0016bafa602b70a787425a1d0e28ad18c1c1ac0001dc4e9bdb4c176165bd00d048374678ac1703981a8540184f0099bb2ca4b4838281f024512a5a142060ca843082071379d32b8054941e203a29c00148294b5cbaad56004f94e0232cccbc0580079e5349e38200026823b7a01a018b91b417814c770e01066ec0996653808d9780b12cc694600c732815b38a7000520a52f75fabe8a82f86001d11412d20602c1600c24a0c89c0173c029c00148294bf581afa2a0be18007520e0114a05d20e0008306f2ac0341207b0720e8000757a8f69e9bd929e4943b8aa060030818a76522100181607a2954e02365e044001482958c9699500a0f39ea3d12523bc3b0d2652ddc6f9840a81ec061102cca7011b2f022a25cb0013140588a8a724a3bc0d121330ba447a2005e54c789b638e840e40b01202f8b72824be9a9580d125a9b1289e6510b498b9b912a000a414a5ae5d44c92851ce64539280005296be320a0b496aad85b4b756f2e15f8c08a42280e84944b22f37ed9d4780c47e494538002905296be320a0b496aad85b4b756f2e15f8c09140744484a06e0d818200cf73296ee40c0584c3768d51f89645ca3145a8972c004c517f000520a52d7c64141692d55b0b696eade5c2bf1812280e8890a6925,
0x1504dc17a8ec250410651ad648020a41531f26440201962a6ad4a00000c000a414a5af7a9572b4208ae9461420184f42a90322c130dd865078508538002905296bdea0a01d17cafc452a31581522242ad948840060581b8c11b054800148294b5ef50500e8be57e229518ac16a94202005055a5b22421801816426e58008fc1d44801b942000520a52d7bd41403a2f95f88a5462b05aa4a0a901f010ad8a69570080658a9ab52800195322001839572b4208ae9461005624e00613d0aa36c201bb22e15cc513800605909b960020dc538002905296bdea0a01d17cafc452a316a92824cac0a10100282ad2dabc224141adaf0004005cb000c64141462d5250134932b02444e00785f3c41b0302242c0188f208c5cc054001745322495e8982509214e02365e3104d9b61006e5b82f51d8000ba5ea55cee42889924403cb50252d6580db16c3fe000ba28a55cfcc8880f2d4094b596036c5b137b120005d2f52ae126410591d83381d09d35c03e0219032a64441088b7c00a214780f51900113b14619c0a8dc2940002d45b86f162108010010344884988b5062182803e2a421c1f80e23a0549422403059c00148294b5cba8ca148b512a3216ac590d41995d80d0d38ca03407137952046670ec0d740407c041262f04ec028c513c0114a0000ba4e03795601a1ec1c8170740c991024060128ae8430820a07c25c30a24512a5a1420549422403050800148294b5cba8502ce8a43d0e20684f8002a72325a473b4c0482ec2c8b81cc0d44b22f37ed9d4728f0a804c268005aebdd7eaff606be8a78742ba290af2734a6a7ced1a8332bb0118c60e058c6016f1dc000832af56aadd5dab2bd44f85215e4e694d5311a4b8614d41995d802c118de0640a07c07d02e9685093e018654218410389bc0a928448060538002905296b9750a0538a12400546e04b81244cb402d10829054c7c80b2840680e26f12c8b9463670446ec0993c,
0x11469ac80acf4a279965b4b02208c0a8484b48944880c27a70cdda212586cce732910800c0b0c11b029c001482958c83a2bb0a0bed81229518a396a9292d0008008a61743905a21b35e5c4b609b222a7011b2f0fe6dc4e2e90ae608818400422c00623f73229c30a82376884961b339c2a4f302d26000c0b158196351a292b06adc17a8ec2d0e58050062d65a8a41531f24106500029052957074bd4b5d5d972564534378060f40651c80055ca28828f50785347a93d0e8548001482958383a5ea5ae5c9252f65f6be57e2fe6048a4282b25605b0c88000de6b40204227e48c71a7a64802157801014018a41531f2488002aebd4b5cba0990a25ac0785f3c4181121600c4790462e602a0014c9741245c84c16a02ac585103b1f0003072b49a05cc268a91d0174dd9e61d80542425a09a5082a039208001572b20e97a96b9745765c8a79682fc10c098ec5d41e4005ea2e85c9e73d20de50802800540b68870d73b2010a11565b2003071d65684101629156659cce1d81ae07c041262f04ec0280018a1984f000c1c7595a104058a4559827284670ec0d703e498bc13b00a3144f15629ac58912af002029a289b222a7011b2f0fe6dc4e2e91527981e0f50422c030a8227a3109c074284dc17a8ec250410651ad648020a41531f26440201962a6ad4a00064401800148294b5ef52ae5684115d1570181548b0de0986ec328a7000520a50745f2bf0a82915612a07a8031c8298970ab652ddc9622105620944b960023849a98a02c0dc2b9173761e41c8f5000520a52d7c1c5c82824a0e8bd97dafc5fcc0914a91560ac96a94d14c3902b9823761306f00c27a29c0100110c1408902d26032c0181625c2ac6a262158e581b8002905296be0e2e4141250745f88a548ab0564b54a70f53b06700f80829a55d95322164014428f01ea0100cb15356a5000000c1cab95a104574a45589381e03d49c152244abc0080a18808458061,
0x162a3d54e02365e000030b03c429c002d912a24af522955c4bc23056086c002412f320074f1018448080f2363000b644aa290585d42886f338c00240430261509799003a7880c224040791b19bb0b437d681e7000b644aa2955c0b15e9750a21d0a790401c4748200055d7a96c09333606c4a800c1c919262442ec264c981f01080da919b5b001028a162c44ec029f4326a443798c0000030728f56aac87f19940675c020516a6ab4c6005000318c78d700183947ab55643f9c61933aae04039e81486a0ccaec0683341180051ea40c79d570201cf40a419a6a0ccaec0f408c6300518a35c380661800008328f56aac81698c37612c8c07e1280017ecac44452cbe00c32c05c391002f829c0022951ebe91006e448b58a714a1340309e88a13411cdd8a70008a547afa0dc538a50742f8a58660f648244cbe000c1c14025905568b64c5a961983d8be07018c00c3217f17a4e4843960e60041b8ac19e3703a00b0001bd7c304c1c0b482a8f532a356b2295b2534c00980f04fc13000258a3d6b2e0254134bf80260eca5ad80a1b2e7c660f648244c0060e20aad16c85024412cbe23f732030450f914e0003797412a538b9dea2941d1e9153222e214e02365e269920080125e4199e22b610c0993c0017a8378952e85cde914d1f21645da01050288748f95cc7880006f12affcb994f29004c2a16d08656c0006f12a5cca7bf21f254c7c9480017a94c1790ea100e3a103902c04a8ca0d01e447a200d46dc0dacf4d6003074d60de5d84c92c0086b8d68000551b5ca82c5784140124520a778961e10ba8c4a6b162a40187aa9c65e70c01816426e580080c27a36c200211606ec608615042717496806e2a4f30ec02a1212d1041941d0d4199148334eab8100e7a17602314e000a414a55c1d2f52d7576a4114ad50a0becbaa8972c004709353140582b9170018c96ba295aa1417e2fe2501c4608db0800845800f1aa6958b006,
0x10f0031738991ba33c561660266ecb28fa3a05442b931698d98e995c03a6bcb8b8250c78c1021d39ab6ca08050005e4599631301e062866180234770aa0ee2954e02365e0459481a21627cd20281f0b41131950861040aae6024ae8db86a04c48c0b10a14e0016c9755ac14026a241de3bdc818d0940c8161a133c69088000c6414094ad35eebf5822b45f0c011222826258c60366000d30770341c42b8bc88d1985646c8aa020050c807709eae8db86a04cd1c7e10b13e4800100172c068598783380016c9755ac140269282148e833199452d300060e55eac95aa8f15c0148f1643583fce519d008034d510a6988a4710340b0c543d1a85a0898092863c66542184115c50d2f27d4840a8dc32d6be65045a8302a7901013111a000bcaa33242a80801432049c3b85b5746dc3502628e42c4f9870340016c9755ac14026928246670060940e4a38969bb500cc54fa5c30a5690681612cb14d22c425668c218410503e0e995c03a6709f16300a7d4ed164358198600ee14e0016c9755ac41849b046005416aaaf56eaed595ea3500c85ca2b0188b4dfa8c14e0017bafd608541109a4018224160720f64b4d099e2a04a8538005eebf5823002a0be016ab451e8a2551a3018b9ca5a056ce4200b05a37612c538005eebf5823002a08a256074342d9c7d0963a0544001505688a11022495a678062e71322ec2c8281f04f0098430826ecb28fa5865442ba611584a8188a7000b64baad6126c00a82d5568a3d1499c018250390ed20029c00150444899102240ea3e94e0234b2cbc7d000906804c81270ee16d5d02627e0400a0d21f461c0100116204403104034000ba8980a0134921fcc1e5e4080141a43e8030fc240003190503f983c93904068850bc8005300580614a0e2a18f29cb2964108405a5a079cdd99c6fc00c0b026264dd40a2af0020dd0720d0da049732dc4b4120e80572a00c40c22425041471b240105e4c8819,
0x1288298003af7604a41513b03e0210118f24c5e0028c513c0114a00016e24c45a830540d0669675221bcab00d1621086482916a0fc3e0005b25d56b14c5ee4ac5989316e5a4928173c0c28489072662ec5a83f018708c701a14e968241d31eea18f28cc20a0359200802c6440006f00c440978ee084b40f38152420016c9750a25317b92bbd42481535c0de2c42114619c0a8dc0b712622d418002ea14495ab455ca31588930f06ec0985c0b465c060b30f029c0014c5eeaf5571500e8c10661bb0262642d14b000bdc3a3042922ccdd8130a81686f8005eeaf55707460853c3c3820002b9bd0dd0a42e02387606c5e82a0833761182b09645e6fd6e28e51e030850d2166074f125a09042ce98f750c795ba8cc0200510481657e3d8a713227e4c42195b6ec16d5d2d03ce054db86a4de0701e898002e580d0d922600c3207814e0016c9755ac1403e07c51a001822f70e8534691052f4c90040163220658a8f51b4128000d21de1f40b87401636c1600c2141788e0a70004b16b12a0964996a2f85f4c117b94a250af101ab52a01d459a7b2e22b4428050003186b8b20e03b8a18021666c0468ae00c000962d625412c932d425080d5adea51ea45578ef2389351f9c0000b81821510b647126a3f01842d431e521474c7ba5a0903bc1e8a553808d9781128a44c660f66ea0509912302c1f1681e70b6ca4420a7000b6719050096b80490955ee4a49882c112b9c002f8600bdca590b0581d4e60005f0be97b9492142b4428050003186b8b20e0374291d31ee6ec230560ec0909789645e6fcc428f238179681e7000b656909212abdef529156aaf11214f1de6ec0993c0b44200b100000c117ba2429a1f00618d52ea397e06d41a058e00a70018c9701294068942da9c046295978110041f02d8002584a8933ab130030c6b9051cbf015aba36e1a81312302c53d4e02365e044e00ef6520688589f21429c002d92eab582804d,
0x101e17cf1060448ba8311e41180597310d4b4000ba2d70e852a670950f81f0498000e85284a9732a05d037bd216a39cb4a50122618a40000de5cc4a94f12602c0608a14e54c001740e85284a9732a01bde914e0f8e08000ae076288140590fcde8bd0333c4079120760124a01295b02a5a80b08b08210c0985c166dd0d320f38e100449bb0a60d449a5a0f80016cad70e852c3c00f1aacf45184916022d79078000b64bb244484264598341c42b89f0000120953783b23a3c8dc06b506078508151fc1e1ba1a53a8b34aa1342926ec3c86811e120458005b21d0a5ccf0f803c6a80903628c8088b070554002d92ec909232441321e04b0d31d8054208430f81e1ba2cd2a84d0a49d4090340dd8790d023c868221168b1169eb000b656b8742968a049a9c04653c41b2f1a6258f5a2d4581e1ba08e05e750240d00d023cdd8130b8000ba0742968a267af70f82840f12b1fc0540d8fb0005d0bb4cf4889184a4ab44e1e07d8966de029be8002e88791022245093011163318301b3000698018cf17c17814c4b1eb45a3b98c94f53808d978222201e16e08337604c2e0ca39810c2087c0503e12d0a102aa08b72240302cc002d92ea22c650b90641a00b8002eab5d7eafa0ea1f0570fb1c020c5e05337604c2e1512f8258f5a2d194731b38d31c40d0001755aebdd7eafa2a08a2f5874044170099bb044328e60430829685081a3a015c4082b0389bc0aa822dc8900c0b3000b64baa290f0328390940005d56ba224401d40d03e1901e03a16537604c9e04308224cdb86a1f48b9af28c4c659d910ee16a1bc0300b0843242b8d6396a2c45802002068150b41100fc168290f80016c9755ac2cc97815000b644c5ea55c8a4490936364542a096532a616e25a090a697c00c3846382d8125ccb40f38a725e054db86a08210c598ee068334b3a912ac0345a86f16232421002002068150b41100fc168290f80016c9755ac5304598f,
0x1200030449961d205d2d0480ea0b0e98f761c2300b2e6116580581e214e0016c8950ea1e00608938c0c83a82c61c4b41404d318001c429c046cbd920080661d83612f122df40500621a1200785f0c0890b00b03c4188f208c02cb98e98f71d622c660e70f029c002d95ae3a474a6f23aa0c003f48005cc4989127c0004883b23a3c8dc06b5060558b0061922dc001740eb7a9590941d6030341c61720c8140f80f61f43703b23a1ad418001dc2440ba5a1420780ab1600c3245b8cc19c22c538005b21d5598e7596a7011b2f02ac48005ea1285c45b88c02cb985b8002e8acc4a8ce16e1441b0c91160e0048ce000b643adeb1980658ab4616e69c1a09d06641406b24010058c88000f41b17300f0be18112160160788311e419822c1c0005b21d6f5e0e19c030a491a4b8614e30b90640a07c0301221282184102ac586488b07002c538005b21d6f5e0e1283300784536e1a4620491603f8001740ea5c04a17219203c2f81e0c0890b00b03c4188f20002e85c15989516e03c229b70d2310248b01fc1f0001740ea5c3072ae1282440ab164de0940060e55c250b987c0683885713e0000953783b23a3c8dc06b5060785081562c0242409116e0016cad70e81e087a3e0de0185a83c0ca4181c83a184abc0083702c178061031661e1b993d0f223c9b1091a246c200211606085386d186200dc9bb22e15c30a826e0bd43e0d534a404ea0fe090244458005b2b5c3a17216e5d4ab8ee21c43cc880000c0016b874294beca42295ab7a95eab9566ad02810416a43cc88000f4178870240744181c80c01629c66834000528a41507a6f51ecbddbd62cc0786916022c1c155000b64b90992d45b8bb07c01e114db8a31d6bc459aea4b46987f0b50f81e0458005b2b5c3a4ce1224f0099bb0a60d40613d6fa028869cc2ba10c208281f0970c289144a0558b0090f8968538002e8b5c3a14a99c5cc5a8e616a4f4dd85306adf405009,
0x150610c2081562c018500ac0140016c87106e72c45a493120302e09927829c002d929cf3c150420040041b82a1680a41a88810e0fc7707c00c280050ac000b66552290a215c0801411a4f80007c076474791b80d6a0c0ab1600c0285609f4b2a7011b2f14049cb819f0ee00c1e898002e58138641d215c002d95a61404593e0001f01d91d1e46e035a8302ac580300a1582344f8100289654e02365e1dc018641d20f4278fc1d448142b0816c280002d95a614093857376394188e90fe6dc8b8576e0bd430a821d83f86488b16e280050005b25c8561bb1ca0c47487f22e15db82f50c2a080784536e1a4248b01fc1e00508b070330002d9bd62800f808274668a62552ec010b783b23a1ad4181562c0342c3150f40003e009000252f59730f0415920083220658a80068c0d8288ce34e0d03d0a013a0cc3600f0be18112160160788311e41162300b2e6000b644a80a09a63000388648020198ce0ec0183611153808d9795b086b9c140590fc6ec3894a0141cd431e50f003c2f860448580581e20c47904588c02cb98002d912b7a85023f3800003a1510e63bc7b0a0000b644adea29454005073002028561b43a63dcc78d20ce274c6000710a7011b2f648020198ce0ec0903612f1222f4ad2d03ce6ec4980f0be18112160160788311e41162300b2e612c8bcdf98851ca3c3c0005b2256f514f1ec298c783f57a004050421a419c4e8bd1cc67915a0d27252d681e70960a02698c000e21920080663383b0060d84454e02365e56c219cc01e17cf1060448dcc311e41162300b2e637611c4525a0901e0002d912b7a8a81491405fc008e972c028018a03160016ce0e51e4155a2e00a0348cf1803a63dce28ad0ec19c1989d0d83a5463990960a0268ae00c4454e02365e56c218d219c1f47c80f0be18112160160788311e4116231731bb0b44200b00c14eb40f3878000b644adea294540a71481dedbda002825a0c49507d,
0x10866ec8a93c01829c250f40001c253ab129c540a514813e008138d81b833ce98f70a00f8168292180a80e9e2024b994a80a03856c101e402a6dc350ca0820026514a2905343792a9520b4ba8221d8bd41116a02c0010f22044424af52282e45d046a3c5504d93c8ee1c02d41883c0ca99d32983212344958e50fe6dd0582e07e2354e02365e63c3e94262c0189e0db080308458211601b4618803723b0058952e61583204100129e652b129c528a414d0e81bd14893110c58030311ca1fcdb83c0ca1b461b452807ccbb8ee10622c108b01006e4760950c8000492b129d7a94506f452b4d2629151a89846b96054e24a393f04e48c0b0005621bd14af960aee045a172c4014fa2181e645065930168008138a61c886cc503f0060293fac221e644000d472c0a86100029d838b92915aeb5570a2605a9287f104772220f101506615c000925621bd148980c8c44940150c8abc139051c6c90040163220658a8f50000181f80012453af528a0de8a569a4c44cab84189804e13c3b803014868550d468a3b18b00672c0a89109500053af52d3498899573b91321900605c0c82649e01337621c418a70001c253af709453c6d04a2000304a0630c81c8408a700129d7b94e0ea21c2b19522000253af72a2190180e01f44dd179bf51c128320000e129d7b94f10606c4d9d211c0bc7885636c0902b8141f00a02582e07e259179bf6cea39479bb0001c253af729e1d0323112d40580a8f805012c1703f0001bd1497213015c0daea3a42391008f00132f072fa1320dc0ab1601224c0014f0de248b98140280a8002050020041500025a09c1380a0018cc151b107e0002780a0ae3985c25a1420784b063102a3c15013116c95b394f53808d97846086104dd8371ce4f80007c076474791b80d6a0c0ab1600c028560a0000b641f85712c18ca80bc0a622d92b671ce53d4e02365e20c150b808e9685081e27c0003e03b23a3c8dc06b,
0x12e80a02582e07e15c4b22f37e6214728f0286ec2a0550ee1042184a0001c25394f17a1a86507237e251179b702a3241c0781ee74c160ee0f63807680094e248a7bd00ea1506489738eb8c6e8381dc1ec2a00c12818c620721024f08a8d814e56cdb0cf1261042184a0001c253ab10eebc8c980f08a6dd8b0690ee2243a8dd1a20c0c08c255e09c0b05e2361b4618cc0485cc2184a2e80a02582e07e6ec248b01e21584b063102d9d4728f17a1ccdb0cf0001c253ab10e83607aa9c046cbc5a8b30bc4189b1090721e41d0d80623957503c0ca0840014a2a0520a7bf57fa1d037a2955cb4dee8502ee1dc080013ac12c170bb3201dc278034263f07512000409dcb02a1a486cc500a07e000a786f452b4c282d75aaf546c10201412c1703f6522101500029e1bd148505aaf54948d2326b454408037200307099498911820cc0ae6ed028f41982f05625a090a18f2ad03ce0a05101501c0fcb501617a310498410861280007094eac44c0cf1dc2cc0b8323c04703d8e01da0025394a2a0520a7afa600c117e87519816c092e62d4059681e702a27cb98562209a4481333fc0fc3984100129e651722a23101c0c93c42c0760c412a000b90754989184c89f13e2f05609308210c250000e129d5894e2a02f40703f144054140590fc5a80b0410861285b37438e100449a611e1e4341bb12818c0007094e5c8a58bc07003c229b7146124580ec12e000b91769989104c8b607003c6aa0f0d22c0808ec6e625c2b8aa50818c2184a38e1003aa114b8465861bb0e42040007094e5c8a81491580e0078d541e1a4581011d8dcc4b8a031cbe94b82a000879102229945c8a8149998919140aa420720580950013304c97512e0081385007c074f102d0520611209703856c150125cc0542097e001328b912a24c4a04c0a002ac58049e2066000492b12e624cf101562c0181988d0820886b02a2e4258318811dcc64a7a9c046cbc05893,
0x10f64016302e07e6ec2b0b03c429c00070c1ca455a02d2a02551486305012c1703f09a15c0060e5682611486f0ac56065b291080a83189a4b41202b07a2be164999fe07e7009b8941fa00c0504406c144b08730564400980094cac157a8f5645442c3370b0de40280023c8a41b37a0a2001582af51eac88201300602822005000018428ad1dccdcd48a86f414509b960545841389a2209682415f026455249c026e2507e92405874c7b8560e6001582af51eac8a8ad22517a8319b70d40687e95f02a4740703f1d61cc002b22a37a84a0565f2680bdb2772c0a81f800c1cabc282d220a13422112156be43386c5cc2180121b3140fc0180a426e58150270ec72c7a24931ee202201e448274f23240100581295b32c05d2d0482480b0e98f702ac581b0bf0ee31020843018250318721022f49e115094158538000e129c1e8030143905303f07a294000505a6a29489290ec3b0108b00160305e0ac62c3ec398bd14e25ce38654c41dc419bb0ec000384a70e8158028001f63185d05910a3c0568b20e0544258281440381f96a02c3b80580c1782b02b077376054208430941cc5e8a71c020c0007094e1d04c07605012ca884d318001c404413a7919200802c079120760121b1730005601bd13aaf12a5cc2b0280960b81f8960c6205b394f376134c60007101104e9e46480200b07703c8903b0090d8b981295b02a33c208430941580007094e1d11308312c18c40b677322f45607314e2f02b9bb19e000384a70e8898b905627e09c210c71b6100ee83c0ca308368c31006e42a0a93cc0844e2e901e114db8690922dcf10ee1069bc6d1730861f4a100b1e21584b063102d9dcc9b6302128dd80c1782b1000771601cc5e8a70001c25387444c2646780204e298c78e410c4480192e1563501b0bf68ae581521b078194c500a0623957503f000bd95814e0e81bd1317229452114977604be57f02d51e1402a0b60422c0e3840,
0x10ea2502b0ca11477c4787e2662405f03f598881a101a1920004a0752e05c827a3e02c43d290914005bc0000907647435a8302a8c0002b005a250b981c23a0381f81512a0004a24c2ea068db86a0343f4af81c02a4740703f0a80d85f8130ec3b49483d09e000382b055ea3c2586e0761ad418150003b83c0fe50412cc7800c1cabd47ab30ea250ba05462c0548e8c9392003072910ea250ba3f80961f89989017c2546508a3be23d1006a36e0548e80e07e0014787529c250a81750384b4140a201c0fc060890b6049730ce5a079c3a82c3a63dc538005661d4a7095026cd8152863ca2800f2950140611201c2b6080f20111dc12c948736220a05100e07e3383b0150261042184607a6ec00070560abd4787409e2c83807206c2fcc78056048e8428ad2c485c0007056089947ab32a02541684b13009c2104f1240ac2a046252dc17a8a93cc271748ee016031ba0736e61542002101e114db96d36c1a4248b00c60d85f9c931ea085380094cac157a8f0e81bc4c81352009c491ec6ec0a815a7c0623943f9b76f647dbd1dd0781942a0460aa101ba37311ad9d75b6109a2a4f3021160271748ec0c66ec2b0151f00a02587225263c5705807a1bc1b0511501e8098000e0ac157a8f5641d89626c4a27997a8950018384c86f2ea18c451df11e8806507e2661a8db8151f00a0758005657a84a2fc0ea1580a89517c2408e80e07e3acdd84a07a000382b2bd42517e84b02a255be82a05c12c5f03f120104218460012984a2fd0de1284b31a5f6bdc0639940ab702539014e634010270841401f02d0524300e9e2024b994a80a030891800430ce74c7ba5a090a18f2828040791be82a17c0fc2b0630001c307226522ad01695012a1c80607b25a29c0002d2a0be17e94a2901d42500c2164283d92d376118250a70001c0169505f0be9802fd5ee19cb501601c0fc510f809a2c0f1000c1cad04acd00ac030340174b4120391a2,
0x12661f84702f22a170c21971ee74c1608930a9708d149000ac7070752960dc0a83705e4544c9df1143dce982c0ea3e01403217200307075292094cb33872c7c49202c4944692e1856ec1500180a088c1415887086105be82a01c2f81f96f1dc05d2d0a103c4f8000254de0ec8e8f23701ad418783c4030968281f074cae093066154538005638383a94e2945202104f1447240708d516a31170f805002c172c6174400061fe07e4cc210a7000538a50752905c82a92403a03c2f9e20c0890b00623c82300b2e6058030969d31ee0804f8be07e9a4480a70001d4a714a2905c97e8421fc068001724982604a02025a0a05100e07e0304492403a03c2f86c20ac9004191032c542580006c2fc21060448580581e20c4790460165cc1d42a82c3a63dc2c0a70ac000382b00308389c9085a079c4b31a5f6bdc06073732815b3a863cae40150a01900f80e80304c4c9ba80155e09c82b240106440cb150960001b0bf024a54050186001201000f0be181121600c47905387e0b20a1c303f1180597305704a108ad84308c0f4dd8b03c4160000705601d02b0550800840637447e34db980f1aacfc519740922c03183617e0547c0280940f4dd84f0f00e00585614e000382b01281608a0f32cec883a1522d8dcdba0311ca1183f84a07a271748a93cc00c0512e156351a2a620aa101cb02a244abc1390517ec90040163220658a84b0000f03282111ad9d75b6101e114db8690922c0318153360fcdd84f16e1f0030420001c158094bd41594e0231eacbc3d00055c4142580c6e81cdb98550800845807d0f21fcdb8ec0c60d85f8151f00a02503d376158770341c412c2c0a70001c1582af084510148a003c1088602a03aa5405018448c00218671dc0d07105b024b99681e73a63dd2d04850c794140a201c0fc101e419c070258b03c4000382b055e2542c3820000d9bd0511dc0d071000560abd472b203813c5b81c000ac2f502d,
0x10441d4448dd4360f03298a014308458211601b4618803720c47287f36e0740a0630c83e00c174050128129bb07edd81502b07a259179bf6cea39478290880003860e0369a05b01b001838b90992e8910bb01d4308ec378b50781942f11b20c4d8848390f21fc6108b0421b4618801d80d06681d160a08689b908a6dc6509645e6fcc428e51e00158e0e0e81bcb9099290528a7ab45ae0891f01621e4385a83c0ca2cc9b8bb0bc46c831362120e43caea18422c1086d18620007b140927244b22f37e6214728f000ac7070740de5c9fabf87fb004ba16a290528a7ab45aea440e8882807cc6d8402ee3b8130f304463c3e9422780c46a34503a3943f9b73064246883c0cae58150c20da30c4588d6cea3117021160200dc8ec0160300b87302424c0c17414e18c0a8f80501281e82537611000070c1c538149676440658a80029a4e0258005638383a17229052af52915aead15702614c5f509b9605409c0180a2280fc002915aeb54284890442d418a674ca4ad0582e07e12c9480094c1d0a414abd48a57dcab9632d56a85044e074e38401122d9ba0000de5c84ca4429605ce38400ea2d9b98000de5c84ca442920488280d648020c88000964a4110d6054030539720241cd681e702e815b387e0b20742184607a3dda2057376c69431e50502880703f01e17c198180c0890b00b03c4188f208c02cb98220000e18384a825154a11159100001d26517299891914222292075460966cee640611014e0003a228444538a522629005c0614b2100589ca0e14e00158a1e2a01be654cc48cc111422229c5295ea27024009209452cec881d0320502880703902e968242de07e2182803e03a0b4148ca006028131326ea0055782720a035920083220003787b02403c2f8330c0890b00b03c4188f208c02cb982092907a3b42103703009400070c1c1d42207c05e0030707555c2502083816e13c000751285c8178151982f81f890,
0x103a000b91702920a02702b1040fcf880a1c24d46082a3f22b4428050000a12603c22c40c188d00fa63c3f8131641c14e02365e09c0b0741bc03053880030084093705ea2700a8af136038740a902e130308141d8098080730aa09411230002000a760e56a0b4802afbd40a4609680540bd6eb0471c2b4e282703c058080002e40b557a8a290528ba2295f6c097e2fe52ca31472d55ae414140ca044094350130017a8ba82659c6600a9542685240801a03c3b1ba0010017a8a582517c0fc4804c1720400d01e1d8dcc00800bd452411045026000b58203c40480009503c124090002de074348120005b40e26f01c0004981b37200400400030798008007fe05d74801000fec0aa82002001fc81436e004003f60262c0008007e8048db001000fcc0726414e2283f0c60e05bc0003b0d6a0c770780f80245c0474b42848c02e6fa0a80711d17c0fc140f802a8900f014024040000980020081d91d02a3b83c07c06c144098010240004c2b2028030a507150c7943982c0a474c7b88a08e9682410802c169681e702029c0014e12a04ccf13705c0fcdfa8e2302ec1404d04804c090100002615914f002b411312801c0fd0086c0241686f9050a2c9004016322000008020480400009856453d5a81300a000008c518035c59070001839592b505a008b18ae09630037800c1cac95a9050020705704b0043746f80d000c9004024176460172055b80a05100e07e03c2f9e20c0890b00623c8231730b801852838a863ca1cc160523a63dc450474b4120840160b4b40f380102029c000982e40480e01962a63082991000ac1592bc05441a36ab5208009a10fe0400004c172128004178130a20d8dd84607a10c500b1004044030010480240d8000e0040822de1b20fc7502a00183c9380201805c398122e80a02503d3760bcf10b00120900580603629c00070132004c7a072602d104114020004eb0034263f07500204ee586903a,
0x10623403eaea11a02175b6103601c1203f31e378260610280400601f00029c00174294520bbdea0041381588207e7c4050e126a304150311a01f57503c22c40cfcb8231e1986029c046cbc138160e803440018042048468085d6d840d8071380545789b01c3a054817032c551d8de0981840a01001807c000a743000804806026000ba14a2905def502d04855c188d00720197508d0106fd1781b00e0981d04c0c20507a83015e26c0729c046cbc2e8e815205c08000294520bbdea29e0019200002c002360220e60340015103ed9c0680043e0200400900077c000000120008381305e078038000ea0341b00500183c04a4f00c04c0017300e144030000560149d81f010808c796724c5e19100518a278022940ba3a0548172ac0340cb151eaa7011b2f000090180af1360381d04c0c20507602601200408007000acc031676440e8260610280658a87a000090180af13603807820038074030681700a03c01e070040038cd06800159deb0121a865013000528a417500c0b00480605a0015994e00e9598f3951fe0140023b3e8860b12170160f08b103042048188d00fa63c3f81311ad9d4622e0360a54f00769a951260e815205c5215e4e694d760231bc1303081454c4d04e01501e0800e01d04c2dc0800c04a1cc1781e0440b18b00114e0015994ec1c0b4ba84103c55c110250de5ac7702600214c1a81000183af5229520b556bab405802d9c1f1078458818210243849a89c02a0c46807d0fe04dbb02b10426c0708d6cea311701b31e3782600c04a1cc1782214e00c051141e6351a2a0b22e1840a00f0400700e8b703c041cb02a2440987702c62cabc1390501ac90040163220003780b0020fc002b329d8395a82962a12c0001905235c3802c460004002b329d8395a82d016b38cc0152a84d0a481003403c1001c6e80311f82f03c34c1400b14e0741c00029c5caf582c17c0fc4804c1720400d01e01e0800e373,
0x15120140000a04e0040103f00c0100000002200c00129002628050050020fc0012300ce58150050004ac00026000002f5003330054000005b60099e0030040016a004598010010005ac00490800002000288054400000080099c0104b801000002660030340780000049800801b73004000ba000000dd0001772e85200183801e0800381c03a3b0008002e85d80127772c0a94da12002ba8108120223849a89c02adc17a83f0080658a80552804c9c0090602bc4d80e074130308140f4174740a902e0401600719a0d0010002e8528a417700000c980cb1a8d14958062883059c3963e20292429c046cbc772af04e058828050446440986f01a2000c0e126a2700ab760540ac4109b01c02c0483c22c40c10812]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW2_sound F_3 c_K_3 11 c_Sw_3 (by decide +kernel)
def F_5 : List (List Nat) := LinkN.enc2 3 5 (LinkN.rowFun 3 f_5) (List.range (2 ^ 3))

def c_Kw_5 : List Nat := [
0x1003170000013c424d4004d000c5a7f0000026626c567e001979f714000000f0b69f0e3c4c9865a7bc4a25890b5c467a7519574f10349339e678c3e239dc004c95c00000c3a76c3400c330bc2b09c200000307749d1c1a759d305003042d084651d056d31c0c0064e22c0800c0700bfc00648b3569078867300000bfa209ca7187c00645593893000000bf4009c000bf000bee6fbe800be400be1cfbdc00000006412fbda6ebd400bd1ce00000bcef263e1e4b958734009b6f100000876f000000bbc00000009b000000000000000000bbaed00000bb2eb00000baae900000000b2069cc13ae83461c639cb7280041ae755c259ac329a8000000000000001050a9560a6e64100055400b940086c008682f000b10021900269b900040c004081c9a06d862679988300000000d00389704ee3405541e0cf994004b4004b020b885c85e64000002580054c002080f98c230015214c5b63400001002545a195c9384b03fc00546e1190ce165500000053c00002164ac816321562dc88500098800b82130012a53a12628003fadf625c7718947154d62000b78af2b83124c524a587248004a0001b1c4985c361a602b40033400134803805837cac3325f97a111ad27498fd37800532dd0eedc614cb976db000dd49610b69247080083c00839234898460ed97065c834fc700ab60a5b830ca3703712581144006fc0082ed8b5e5a3240082a094847f3ed2047c0047a596011d3e8000da0852c575fed6b557e9625781c00b50001dc009580052a556f891242d3000486f4c831c003e4009520613000816d2812533180080e529440052463940000011c0000036c0093c00938473e2021a8da0ea4d9300023c0092dbc5f6011d80b090c506c690180d028110a00204850,
0x1d4000000000034fd3b4dd30005cc000006111545000006b400000f500000001723d0007bf4b000f30f9ac000007b800001ab00000001aa23471000008fc0000000511140006800000158302a0000007b000006a400000007b48c50c000014200000000f212c8b1c000000a70f4c4360c30b000000f13c1135c5413080035c007b112181eb500c15c0000016f8faad001ea22867d28004fcef6a2ac5b8a6d2414d20c00d4395b4ee2945f000004f96c3b5e98f53d179a7000a428cecaac89074883596b001a6444d57a16a0e2aa00347440a25a568aa4001bf46d16a84f1e759ea73ac0000344d0e3ca9b4221cead07408ee3a59a396950f000155953b2fca18e0a01e89fcfc00cf9a479b3da96a44e89e8dd0e3a5a30016419879a8da20033ca8a368d40005de52faa158d39791e3cecd434ea00033aa7f39002342f400003380023300337cd86e8c800cd4002f33478a9e8c434cce9d685a0cc9622ec55a71e100000cc7308c29b8bc86cbd0d780000029a67c44001610032ecb62e000002769977c0067b2c7780000000a62970032b000000019d3a32a00000a580000000ca44aa54000000058000000004e0438b400ca29400327670baa4f2600000c9400a48000002b66e91000000000057c001510ca428fa38008b0008addd77000a349c0028c0032400000000000000026f2376c00c8800000000000000000a2d0b0022a00000000000032100000a28e7001da003200000000000000000ce8939800c7c0000000c7800c7400a210a001d9000000000000000000004dc850015e0031cc6dd8a1e86a14002e4b86699939684661d78a400174e40015dc6a830000000000424b7a0a81758000031900000a01360000000228c6000000002690800227001d5,
0x10000000000e200000000003870000000000000000000000000000006eacd00000000000000000000002480000000000000000000000000000000000000000002cc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002cbe1aca000000000000000e140000000000000000000000000000000000200000000000000000000000000000000000000000000000000005e80000000000000038400000e0c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b9000000000000000000000000000000000005e4000000000000000000038200000e04000007e23ac95e0751d0414642d1f400000626e2477fdb75dc00002c8461feb1ec6e02c56d9fd7f14800000000006d400000000037f7ed176d00000000000000000000040b1246b0f7edf77c001fadec00deb79002c200378ddf7600375dd000dcf7200371000000000000000000007e5b351ec1b02bf5d8aa6c975af8f6dc2bdaf36fdbabb0036ddb00000000000000036b5d2ba7e1f70641f0881e6c5f66c146915f50000000000001f4ae6b8adeb6ad76a6bf69ad0000000000368d9f667ce44aceb290eb109eb0059f21cc216b9160fc4606242905f1025151f3659000801764d8f6200000d8760d7f5e00000d741001c04000007c02600c2e000003640c00472002af2a75cd6c00d68000000000000003590000000000002ae00000d6357000000035600000000000000000355000000000000354d4c000000000000d4800000000000000351,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b44000000000000000000000000000b4000000000000000000000000000000000000000011b929bb5f0000038a0000000000b3e49b38000000000000e240000000000000000000000000005ed1a3dc000000000000]

noncomputable def c_K_5 : List Nat := unpack 10 c_Kw_5

def c_Sw_5 : List Nat := [
0x100001946a8e0106d559009000d9521ab20017a8041b36aeac81517c18802dc0b80368b44048003705e00060e2083fc132afbd4a28ed1dc6aa55c860c50220b411825566003070ff04cabced1dc058b44062d14069486280020ca29c3b5421c3ece290727c0009484b0e28a4a6afd7a8c4cd93560eaabc4ba7c626c54fd1ef46c5745a8a304e8fc0e0845600025487479ca2969174996d304e91e3e8014031f603a6bd22000c64b48fdb1001488d881d332874800204532af64831604e7f58b23f5585350d1ed6a2290940cf0ced3c1fb8a560000bb94b56209d632b147e69ca61020e0d40601c72087b9a903f714ac000177292d1c1387d47e3b05612c0f4d385209119e19da783f714ac00017728ec5c039153f46c9ab07555ec5c30b16562c543e83f714ac00024c2ee8a18c007008114fd1466ac001261744508958b868484af95eabb574db1b5b560001d10fb1504e1f51fa3d62e868f6b511dac546786769e0fdc52b00005dd11b1604e1f51f8ee62c4083835027ec60821ee6a40fdc52b00005dd10ab108a1d55782022a65ceb22800801c006339688010034c5869156137d6f8dedc537e6ac001272b06bed580022b55ed79ab0002a6909aeb560001cd1f81a696908130150e41dc33b4f36c5d80834a0c0d1da98f150c801a62b1560abcf880400e8fdaab5469a0032bb56034d2d213796eedd1b938a1041c1a81766a8041a50603b8d4c78a8569a0032ba456aa19d3201a696909bc3766e6dc5b838a69e041a50603b6d4c78a8469a0032ba436a87c50034c562ac157a2a3b876c0200747e0032bcd868ed69a3800652d4dac347000c9956aad68e00192b526aad1c003226a2d51a3800640d41a9b47000c7da7b5168e0018e34e69ed1c0031a69ad8dc50004a2d31b138a0005e5a5b617140004bb4a6b6e280052068ed594b0a8008d2da82ad694d81a93476b8d64b51ef6aea7c6c00747ed91a734d6980033db8a,
0x14841fc6f0ab19607013a3f4f8c559c00055cac14628f5eebe57d2d70e8b743aaaf1c4654518cb0d09096e9c330a4f59e84e2666181c27e068001572b051ebdd7cafa5ae878a60714f81d557a7d4f80015821e4408a1124a967a09d1f8381244f0e1000518a3d7cafa0e85359c07555e6c8a32c057ed580022843c5455602747eab0a68a42500017dafe0e852d9382747e69ca60c038e0017e3010e85258002747e3b0560a41220017c2fb0e851d7d8050901e491aa60004b0942d75ba4a89104b5f4004f28c80f21400004e5a81416b9235ac041a5044032695a984a01c435a6800922260babaa9041355200a4409c8002044007e901483442041a5044032695a984a01c43459001548885a680009cab9584911305d56a85075480d5922156400d6b00a01e6c0fa9af0018c9582005aa14093af901403d10b0056400d2c945488003192b0400b54281255f002807b6a5727dcfb000c648002812b5e80340a04800a700551811d20bda7810694230172e36a2000962b5250260baad50a2b65762ec1ba000962bd250ee172005380484750aa3023a40012c56a4a16aad95b6145718106940f572352118b8da88001305ad790106940f414b5222606da8000130b616e9755e20152e9251f8000962bd250489dc2ec002050281a51a83740004e922b59701235aa1a1211f86ac250700af1fc0f0298606a6ac013a3f000af4a60954521b83a29f3e608c128d84de55d4cafb6700316aa034ac314cf01153ea780002c722ae157aeb002cf55200009c141d64845aaac8082c86940bc0934f11616da700005aac159973522a450f2f83680441690c5643140060e2083fc132afbd4a29750235e287496957398003071041fe09957dea51517d59009000928dd97c054ba97d1cd5e463d7a1b40220b48621d18ad557c800c1c4107f82655f7a94546d8cca4427a954d6a45758c4016ac9163570017a94928d51c0217504f64ebb148aea,
0x104e8fc1e06403815c002f7532c114507429acb013a3f0be6280e0de000bdd80074296bc013a3f0be84c0e0cb000bdd8007428e94413a3f0782bc0e0ab000bdd8207429287411a1d25a55ce60003bca2a2fa2d09e5819622d6b602daba96000000045ea53094004a024a2940000e06e0a5804a021b2cf92822d09ea5996b5b016d5d690db14003417b4f2484ec1483d6a40000406a00a0195f8261aa4947e0dd220064223530005d4268954d8311362f00006e0d94486b69b116a5109e581498c40167c804a010d20e5ab800bd4a394c0086cecf804869236a5c1c842000a394a0e0012b497a1730018c82812b57ebd0c98be57e0186d8a001a0bda78102842056e8c867c795a6b4a11607d6922f39a0a8be0420720252624b524d380063255c09ceeab22ea0246e04d518be002921476864f6b51154594808706a0041a52bf00c480d12f42b23a0006322ea13545892244141692dd00a4947e110032111a98002585d4269222504a84aabf276704028065e84817caf82b23a04e9a20520f5a90100f44ada734a0940395fb4d0018c9572b22ea02426a8c560a2d47ad55a41a1210fd03644c330e6286d40180402509f0488135ba210789093d8d38190a702050840b4d6940bc06b4f5609580063255cac8ba80909aa315828f5aab4d5f814140afc0063255c1355828f5aab4d6b256018b48de25618c001c8904716b000500f1648808691e2607d0028065e836d7c99317c60050000c64ab826ab051eb55698505acafc3aaaf3f06c8a32c057ed598a8000e85456b801058a8d6b80009c0254604c5aa4a5ad06848449c0f88b69c620330e6286d40a696f2146a5a8ab01580015a9750ea530a43d0126d640d34b0441482534d020d29aa83f714ac17900055caf4b60982e05d1ac01a696134c68446a60015e96c2e05d8b517412ad540834a1e42686b1c76a450c73066298ac1a80001301d4a4a7c3f0d599ea7a1106591e068,
0x112a1e9a735d0001351487125202553911210a9c9880a01e0601601e0420741009a3560a15b8040100880901a6960fdc500d14e0c81a04e14036c2103969e98c5c88e66422da70520b4129a6af26a4041a52b856000026a290e24a4048986bab486d8a009c0d01905569e4909d908222268793525600000400009a8a4389290122555c111210a9c9880a01e0601601e0420741009a3560a15b8040440480d34b07ee28068a70640d0270a01b6d3d0c0e71b4024000081b24dd5c08c6a21482d04a69abc9a92b0000135148712520244c0da126cc81a04e17c2cc0500f0300b00f02103a080190a7024adc020080440a00d34b07ee28149ab1344448413b248b49a926609211804a010d210889b500a41682534d5e4d3d5800009a8a4389290122606d09351cae06399f022cc99d80c00480d2ba065d6ad80060e012abd5c2b256eb006907c06600004ab85640b55b0113428b59d800c1cabd5e02c566069a58b10a6ac0b9353102509a69b72ee7f9151b63b85d8ed800012b4e6c2f7494265380f946a9c00600256ead0d700005983813abc3b29c406002570ad48e0f946a9c40002cc1c09d5e1db532030012b66d2da159800059838eb9f3046094f9ab856ead80002cc1c415018c317080c0383e0eaabcba8a93625d1ab31504e8fc1e0940001d0a7b0409aaf5290181aa02807a233a6650e91a55c801888000c641355eae04067cc1182525a55ce629901800901a5218a6780060e058abc13b3b3e608c12a714e08799d80c0045fc8e0f95420030702c5780a51681105a4311682533cd5001000c1c0b157a8a6b809d1f83c1c00706f0005eec103a14b6b609d1f83c1fc070658005eec103a14767c014032bf1aa1a8928fc1ba4400063209aa65702e90183e03b0bc424224851a96a2240369c614a398a1b50096150e193c2127b1a72b000024c8328d05a53c37a4a012928dd97c000381b1ae8188ba5740003706ca1db2d,
0x13e4344879bb05a648d192b034d2c621533360e42799d4d402dab83a14299c38809000bb5992430ee19da78820e0d404a87a69c0280781810e1a974a5054e0781081d0407cc0200800013514871252264162b336e08c1292e570828f29611c278c2b011176240e8a391323b8810706a06b8060024066f0f90d121e99c38809000bb5991b748ae28dd82d32468c4c16b2581e9a700a01e0604386a5d29415381e042074101f30080200004d4521c494899058accbb8c4188871778003706ca2326a42cae19201a6964147785c2ac6b1568770ced3c410706a02543d34e0008a43880601036c4c9725be99c5d890018008de2670e0d4008a3358080cf926a358ab4dd82d590b843d34e5c419da7ae53dcd480060e1325cd2194a2700445e8ba018009018c7001838162ba5663f9c51f2022cc0258ba18c0001502c560acc7f9bb63e99d449b7034d2c810ee132404b2a0c42e57c230706a07f98e9b6640a291ea7f4768354aa6b2ecc71930040a62985c2e90409414832d376cac31032068138500db5263644d1112104ec9232a5dc310059f248613d53871010c8d5800009a8a4389291bacc9600d20506ada903502c0c479aad06604853b4f6b80880d34b07ee29580192885442905a094d340834a0c0d4d79000c1cb866ca8a52f33e6a89864c31005b676ccd5c005ea01037d7680c0040d43b0bc160231a885602c0c479aad0961502d88b69cd7002022034d2c1fb8a032510a88520b4129a6810694180298a6170ba410250560d4d7932464cbb47785c1420e8eea1c18802cf92a74860203115e37600026a290e24a4018dd646c8d3528c5606dc0d34b20a558d62ad2a61dc33b4f1041c1a80950f4d380028e5bec0c4cb243ba8706200b3e4d5c3104f3bc57c23000bd4021482961bac6c27b2411c66c1c80000c0214628f1b6ae18da6226cac0db81a6965485103b1026889002a5d00000414269a5dc3b86769e20838350,
0x15798381302c4d608c12af63c29c4f986d53a0015e60e3b8ad413a67520cb405b575d00002787100002145802bd492d4924b0123649b8f7092738f0af365e12c060024066f54e86c47c398330fd3f41d0570130641549385e2126a02db4e240688ac82a5d00008a0e86a031d9898f0460954ca710228b5aa9f356c0a01eb52024069a583f2e4e295826c2000bda798d394724223531b07800004dc64a3c4a9510eaac16900947220c9d04801403cd800500cafc551655accfd822395fc68c0004dc64ac8282d75a84a1002d83f4ab15f3563f4000ba632450931331756ac1d5579bc2660d0cb9d6450298342425ae1bc49038064155a78e015e3f81e0530c0d4d5800051e254268714c60300107c0ec2f05808c6a21580b0311e6ab4258540b622da72b302a0882534d0005cc04abc126870048001b439d0c08c6a211824a66226d40470b94c622da72500e4340000938005c4fc00500cafc100d51884947e0dd2202e0530530c0d4d5800009a8a43889537801403020188b28c02c91662f9058a009c0d0190a7560030010150ec2f05808c6a2041a502f024d3c63a300961514880009a8a4388982e60b5599b70681385f0b301403c0c0870d40781081d06429c0903308eae0388f801200176b320180083b0bc160231a885602c0c479aad0961502d88b69cacc0202209a069a583f714064681440a41682534d5e4d3c081bc694180298a6170ba41025054e021a9ab000013514871252310a90a2076069a58811d064442b54004579741b71880d80500f03021c352e94a00781081d040509a69533360e42799d4d402dab83a14299c38809000bb553b32486010040770ced3c410706a02543d34e00013514871252264de0684847e03eb560601445f84119eac5a3b17034d2c4b13a10654c3b86769e2083835012a1e9a700009a8a438a031325c9473ae5643101182525c584709e30ac0445d8903a28e4809ae018009019bc,
0x10ca005718060060031904c56ab4d6aad95b64a0de01c0fe210a0ab004e8fcde07555e5d4549b12e8d598a8104860f9a504a044d34001730e853c26aae2f8ce0849a80b68bce68b90460954ca713e6d38342420fe07013a3f4c61081caf043a14c302511085051a8320aad3c1403d1343c9a92b0496578be1a209a111a9810486d2825022676055a6aae4982380004d2e65401382c1b68e434242100358201284f8244098001305417d2b86000243aa3501895d0300020c410803903f408c129145329c53584d088d4cf9a393bc2a0fd23502a000268952e65451d8095da46cce17d07266c23ac01a40a01eb5206604817b4f09e6753500b6ae0a9740001506691ca6b344054268446a6000268952e6545452350565405083a46a0550a8d61343c8570130641555f9ad0e826c7a03102c0d5600d20500f5a90330240bda7aad560b5c0004d12a5cca882d52e8e40280600e12091b442b61409d08345a00026e0e564ae16ead72544149423500a01803aca70ab240060e2544149420245a0310197f2383e51aafd4a00a974000150668118255329c4f988533cd5001000c1caf145027344030012034a68154d23b4729ac268446a6ad9881ad240688ac8e819817442141044adc0224b2bcba00002807ad480902f69ed35582d70001344a973bd4545459fa47c398330fd3f41d0570130641549385e2126a02db4e5601b0f09ce09211804869072108d9aae582e28a3356206b49169ad080b5d01a6b09a111a981556c0a01eb520240bda7b500001344a9731c054404928400ac11d93a1062e86300a01ec1da122221e140028065e86b43a121476984b790a3542c19aa556a23285095005626c7a0316745f9568ae0260c82ab4f560b5c0004d12a5cca88273f44a1000ff472adc6c1e00445044205d1988e5a682807ad480901a6960fcb938a5609b08002f69e634e51c9088d4c0004dc64a3c4a9510eaac004a2d0220b516800,
0x12e6a75421473f60030712820a7e8fe05152a0ac2c0f50d090854b560eaabd4917a2323d956000c648a10f22244ca5d819295261a121174578d5800150290518a52215240140311807481cf20481940dc280141ca00401ae94a01f10187b51e998ab00752000307105450ae9ff4ce9b0b7d4880a61e0601b81e04201d16adc5504c93b16700183882aba5be12d48068484a183991763281cf21fd4f8244098320aad3c13a3f50a9403e2030f614c303530b85004d8f402090c0ab4a1e60c556ab00005cc82aba45288a591ad0300280795a4ea5990a8d61343c9a930213e2b8098320aad3d1681557e2d0268443ce3fc378530c0d4d580010e800cd6a3b0005cc828950ea54543068484b80668641c02bc1e14e1e00014caba608c0e592de0e2a145a07823a9403e07b3a67f00280600e8b48c2030018388285124449094284136304668f40620581aa7008e00176a6a016d5c3da025803481403d6a40cc0902f69eacc0aa1855aac00014f12a5cd5e06f336024311dd07266c279de33a0000428f1c037a23a964e02100e07f282089a6ab000053c4a9730deab90c2b70500f5a901205ed3c0060e12a02557973404d54671000841a417b4f5e40b8d50104e0aa81da8d21635c5bb4a352428f49350eaabcba8a93625d1ab31504e8fd0c0942d249821a0210c488738da5da021583510001d0a784c25212d69abd79e5d86fa57034d2c30a8e2ee7f9431b650a5d9421361d698d2b8600a60f1583530001d0a784c79ef7404ae02eca496d071430069a582e430231a88520b4129a6810694bc800176524b684a17213098c0824302ad29260000e853c260091285cd2b8090000206d0e7244218230491f64380082c11c2e5ad00337801c1f06c2262d4440841e2d3512a3c2127b1a71072da398a1b5026a7a4851a96a209d1f83c12814ca204d438d4d5807555e5d4549b12e8d598a8002e60243a14f09824d2600557e3e88f91e,
0x13ae4d8d305769481d5819e3b66d80b8401ead580022544c4a0a692a57a6347a09b056161380510260c82a8005da9a805b570487740682f69e3518b00f5c801803804032069a583f2e4e295819e3b63412804031a728e48446a6ab4005ea2505343a92a57a2550395e02a5d8005ea29a1d4822bd2e667808243694155a79763b6694190130a29c0002ed4d402dab85805626cee10b114191281a233cd500100436c05c200f56acac00022544c4a0a692a04e7f8028fa23e4788680110eb90031dd44609079aad01a29c018072c62c88b0d865ca356380e6b0168a884a69a0415622b694155a780044a89894075254a666c28a57aaba6797234a014030480283281b80134ab54b5000c644a095299922b7d6b04a5c07740284802848c3702907ad4800a6c1a8b90032d5006c580780701a065ac0ce05ed3c680446a60415622b2bcd28b8aad00183894075254a666c2bd55d358ee010486d282204d6a6003072bd1245ccaf15e5d000125800bd4021459b658034819800208ac95c02d33a030010761782c0463510ac058188f355a12c2a05b116d39ae0150441286f85d1083c5a6ab00017a8a68752085cc4997614e0480824336c01caf2e81660cc23b2849c024311dd09e1c4ceb4a0aa0c8098514e000176a6a016d5c1a8162ec8ac8588a0c8a54e91941681e08ea500808b501804560d3c005ea2505343a92a20a76d18a5438a198731433782f8068a701c07c45b4e03644da801a6965442905a094d340834a5e498c1fb8a560155a7aac0018c89414d0eb3612410505aa2a43ccf5245c8db0d6428a9c4d0f26a40415629d6945c44d82b0b081cf220355aac00060e29a1d66c24820a1415d17651e72cb93530c2069a587d48c7f9151b63b85d8ed8000eb36124172132ab00080300e9b148024034d2d730f455aa744dab02060f5a918d3947242235300183882850574c094a89554e04121b4a1e80c4b8aad0018395d4d6,
0x10022786401f116d38019101ba0644318200ab40dca475ae01c8b00408a7e5c50a96ac0b846351034d2da39d23f051029a1d1083c5583530a4168c604a69a0011422544c4a03a12a29224cc6a1c36c1144b8a304e8fc0e0ab09a51029a1d1083c5a6ab06a604121815694634002250e8524b99d256e055280451c830c13a3f0782bc11141108874298606a6ac1a682807ad480902f69e001128742925cc4a98d05e048cea234d6634ff34f02090da51763b63d4e991a28cd580380402e0011422544c4a0a69c9002678030b400601d3601a6960fdc50d0088d4caa03d6a433817af22ce4c80b1ca5d4215aa00222cc78ce9db4469acc68043fc155a781055842c450644a075c9b1a60ae6d80b8401eaac1a51c9152d58e900044a8989414d2545c8e980133c0185a00300e9b00d34b07ee28680446a65501e8ce05ed3d79167264058e500240c34d3598d3fc458023211e4d48082ac216228322503ae4d8d305736c1015834a3922a4e91d33b605c7ab560008951312829a4a95ca2302090c0ab4a07a0a1a91760017a8a6875208ae4b99d3056161380510260c82a8005da9a805b571363d01201a6960fdc50d0088d4caa03d6a433817b4f5e4ab4082ac216228322503ae4d8d305736c05c2034a392ac07ab560008951312829a4a96f1723a4030a5056000418820fe7247285f0b333a34cfd1bc4626f4061a50483cc068a706404c28a70000bb53500b6ae1601589b2e2ab5a799e00c01c5a1163f22a5751db10ad500126b31a010ff00e03e22da701b226d401708c6a2069a583f284e295815136c05c200f56ac1482d18c094d340022544c4a0a692a2e424ce480500c6fd1d180140971a313202c15800964348740368900018c89412a05ab656fa035ac140809a500a7f0e99fb32851ce90002584a0954900a2678060022fe4703c35c5d4010ff1a506404c28a70000bb53500b6ae1601589b2e2ab4082ac21622832250,
0x13dcd48003fc1323c8793520002566a83d07ad48000957fa6acd5b5200024dfecd53da7b5a88007f6264d51aa6a20004acd27f46a4d4b510013484988c118d44003fa1261c038350000fe44ca3e47cd40000959a0fe0a19436a00026809322644da80007f024c3386769e001fb0990aa155a780012b33c1782f69e0004abf714e29da780012733dfb87a0f4d38003f51326a0d434e000255fa4cc3d87b1a700099824c4588b69c001fa093284509a68007e6264a094169a0004abf29943c478b4d0013284984a094d34003f212614c29ab00013618290b216ac0003049b28fd462b00013598189b136ac0003029ae2684d2b000135180a2b644ac0003009aa8a9452b00013497f90a214ac0002fe9a688d44ab00013417e8e61ccac0002fc9a20c8192b00013397da06510ac0002fa99e7f943ab00013317c909212ac0002f899a4d89b2b00013297b884108ac0002f69961d43aaaf0008890f2264508911001a034d2c001722d45b8bb1742d85c034068484000a7150294530a4146020041a50001242604a02704e8fc000740e01b8c6afb50e7609587a69ca20728960ced3c30810694635580000e8894a38922ea7e4008140a000d360863040140317b1ecb316584101a0bda79335a4754f52131343c9a90004a0114720c35ae098171aa214224c482747e0f07f0530c0d4d583510001d1129472ea254c680113c3200f9a82124f12fb4e0069b04318200ab40dca475ae01c8b0043f2e2854b5605c6a885089422d440d34b68e40d691332d8001280451c830c578530c0d4c13a3f070618190555605501eb5219c0bda7810694635791fe3a40011422544c4a03a12a29275c048005dac6d0ba69358ab55c07108a5dd0b153034d2da39d70ee19da78820e0d404a87a69c0011422544c4a0951492e4264ff00500c6e52394622c010229f97142a5ab2d60060989587a69c2344b06769e0011422544c4a0951492e4264ba9d7,
0x12a66796a819288694121711345014109c0c45e40280637285c01a6c01c06ca18322da750248460121a41c84201a29cfd0020f834d402b31c4c48152e833275c8c9ba16c0a4342f20a4168788750382ac819ab3aab489996c30c818178274268a8600004a0390a99c731a7e4a60af68e748ba8070081140007444a524492690023a45506523e0002704c5a6b6492a173b45547906107e002f51762e53504ca133b24051f0e634e1841f82708842c1e000bd4f55ee9762e4248389f93b45547922a1801841f82708842c61800bd4f61ee9762e424a5a86f2a69415b8221e21d528828356048538e41863f88584431a17d09a2b07a09ca9a43008114fc8000e8894a3a1636c1150e04d35842d9f1f912e28cc681c1961d4250000e8894a38932a60044f0c80064ece08293da8ad288863040140317b1ecb316589803e508cb0b911c024000da1ce89cb71894462303109c5043c0a709a1e66d84b8a331a0706597500e0102282e0e01a0c605262e168299f835842d9f07509454c0007444a51cb91f94a0b4880103000340a20685e4550d58ce14e09c1f84562e7e40007444a51cb90922a6024002ed63685d348f45701c4bba162a61a04a9a80ee1544123e0017a8bb1722e82641f83f714ac0000982eea5561b8a000934bba4548ae280024b2eea3d6138a000924bba8d6f4e28002492eaa3160b8a000924b9a8a6eae28000984925c4d91b26ac0011395128c519ab00044a544ba9756ac0003a14f44e2a454b56000894a79b1362d580022329e5d0ba356000884a7a8957ad580021f29e3d47ab560008943a14d510dbdab00044653543abc6ac0011094d4c6aedab00043e53525b6e6ac0003a22329691db6b56000884a5a42574d580021f2965c8b93530010004c8600c0d4c000959b21102235300025600944288d4c000939b3004d61ac55a001ff8991e83d15680012b359ff1712e2ab4004d61263cc79aad000ff8499ee,
0x1124255fcbf52e65c80081406c1943f1a509c85c0180736e41c9f1c406444c0d2472e44d01a2060f4048198475706687c009000bb58d87b4385243686c0ce0d52134c27a6149b08b31a0706f20445c7280104b0a816ca10160627b959815044134342f20a4a542d0533f06b085b5b0ea128000744485d0a58981266e4280145080fc03800c1c41569ad6098490941a500a0195f8fa23c194008030018c96984c2484a02803f56e010db0971466340e0220507b515af00241a1790520b47e0d610b6b61d42502707e628701c73a4378e213b08aac4dc8103625d4d2a160005303a225318089010040d0630290ce200b48ea9ea000940228e418642c2218d0be8ac1e8000e8895ecbdd2ec5d1f9bf612a0fd2180407e002f51762e82649db273fc3944b0552148a50c9aa0c209c33933276001128742965d4dc98d0be6291583d14a710191430001d0a5bf812a4ccdc97a4925d49980304c75c0d80d3a4378e200e38e8f80007444a52cbabf9276bc03a84a4567b413a6c0524ece08010281403291e01c71c0007409c52cba8985ac48c998090001a4230493a82641c842266104db04512e0ec002255b2b4d6b2293ae024000690844cc1a2060f4118249d427c0c88988e1726589e9850206c4baa8829861c9b08b36c1144b8a331a0703a84a04e29c0007444af39ea0987ee749780751e28ac1e8270a60003a14b130fc8e3a2101ee18d7b8721a0040a0480ca3e8028063de54cb20002a0894a5ad92504a8912285acb4cdc8a030085c0004e5b2b59699252a64407e01942e00c0700500c6e4a980d0f48181c18603e508121ee3f40083e0d35007554b91b566388cca83086a58eb9193742640d8670d0748c605268e168299f835842d0e9d4092118048001b439d1396e42288c4608e1726589ea5f26c22cdb0971466340e0ab0ea1293497500e010228000e8894a49a534a01cbc89e190003072d65aab656f9282540b480923,
0x1012000dc1787040300122d3fe5e40014c44983af52482e04a8941fd246808ea2131305ac009fb00c7d4fb80a01e56923a430983ad880033aa0ec51152282264771020b83bc208bf060790319120d63b09618d3a81ec8a0083e033c820f220a3d058860020b5c2904568ec5d3300748a1a02d0953501dc2a88247c1c80014c0e85d04ce0ebd68d88f89d00a51c0012c250b48fd126254144fd80500cb107d09d3f64c0a3b100028d84f800c644a1002d2098b5d0148648e0140320813a7f1871323f64c0a3b100028d84f8830018c8942ba5a4ab8262b25ae80d2182304aad55a1f3001838ee02c2067817a9610224e0e502304a6b8fd2c03e46ecf01f342c0080060e2087715d2b05667900625353631d1817e3c800083104574ac15982d42c8154d9fa00434ceb8803d62d8e2083014c0cad09f28a0152d2bf0401202807900183882128400c051494f0e2ae9582d43f414025ad74266ecf01d2001838822ba560ae55982c3aebd1548a137201800632250801692d85bc134ea82304a384979620220b45d0c63a475400803388104768b627ebd043ae400c0805b8d7060290f997200416461080180003071043b84a1002fb602c0982a2929e1bcea1d44443448780500cafcc20ca142170b80630018c8942006048a4a786f5ae14026abb3aa5689d05001403cfa000c648016b85009a7f1011233a80445e93839400919ac03e400307104572acc160fe574748280795f4000961285aeb749504b388014c20ca142604b28002584a0952d85bc134dc91c0f07e86980020c4115eab905a5c921815000264b985a02a90c340953501dc2a88247c1c89dab13880003a2242e852c292d220029c819ab000940390d02881a0b91333d84d89e18531a17cc522b07a09cdcaf20a4a542d1c70001d112174296260e204f2be118a486d0d86708d809000bb55c0710f68087c0540b611c1997d1a4674090a70506ad598222bc054003f3,
0x12e08a4a78502507500480049aa517bb33120031c218834e3649ba4e652c25529214fe8f50d1aa2762582a8271e62682210b36c418ea16830864c971610224e0e51bb17a858011e42ca1ac7603017e104e200a01e56cb31b000a48d530b63d6004019b900cafc4c8ee0b83bd113100400ec5118d180201098000e983af52fb5ecbe17e301604c151494f0a04a0fe2ba3ca91d8803b1442a8650050901e4208bf06075c358ec00200cdc80657e0804c8ee0b83bd1118d3ca59400074c1d7a97daf65f0bf180b0260a8a4a78502507f15d2b942685801159001838822ba572ac1599d709877cc71065540ec741d44ee640118251c24bcb101117a2e8631d23e64e82400a01e648d18983d01acac972004164611b035e014551813ae0c052001006710030411da2d89fabf040003075ea5f6bd97c2fc602c151494f208140941fc574ae4379e531a3ac260856a8008db0c20b21e08ea500f880c00074c1d7a97b30529e414b28090009354a3054703649b9cf49ea613c1b620c750b405c1de27d0986b1d8260b5801006080b28991dc1045f98d1480c0f28000e983af52fb5f0bf180b0260a8a4a78502507e95d3b176eae4822472b28580106b1d8634eb8000e98397daf85f8c0582a2929e140942ba762ae4822b33ca6205d88f0222f45d0c63a45c801059184aac4c96500200ce22d80823b45b13f57e0800060e5f6bf180b0545253c28128574ec55c9045661bceb95b2cc2d8f58802b2004f28c82f2afcfd2c04067c8dd8bd3ae008260eb0d63b0180bf082b58018201305ac0060ebd4bed7b2f86028a4a785057448c38a2236c1f10b35410a000835ea574ac1572b305a75ceba030018395d2b9566ac0161594e073d76a6a016d5c152e80005653c000bd523a41487402750c69120c64c9110c01004c53a9d4362014031f73ea514038002981d3075ea490c058117029e140941fd486ae03882a5d0565393015fe73c981b3,
0x15d2081480e335a0581a99716e003071735780b54c90552e8a57017c4d668842b540046d86701214e0a0d5a162bc2e05304e06881817a1a00601c0a97c16a28c3f9082226350c01a2e8c5454810318a496ba1d216111288751e28ac1e82738e169310002981d0ba173124fc9110010dc48c3291f000138262d35b84950d00a01e2c8b18012c80600f02103a0fceb8060018c95e2ae098b8169ad60124910b005420354160480a00500012c578b816b009248144eb82304a4514ca714d67ccce87b0018395e2b25717ac670270e09a0538ce000260b695404e19d329ab2a80004c16f34619d3286802a09daa9a11b0338d1872008a55790002e8263079d44d01c0138a70d00553207752a1c8020002e826307bf73460401f2d70a4631a3b170d01684a9a80ee1544123e0e4010d18002981d0ba0991d89401606a5c80182c8c210e2dc6b98d1d87ac678552a4504961a82048f8820f220a3d05886048ca353300748a0416b852318d1d8b93b46c000a60742e8267071a336c0b03f00500c820260eb1f447c4e9476200ec51000c657a97b22929e144388ec08227c418bf06075cd18011881ac7618d426594f280301403c0c01e042074101d40005303a60ebd49217daf65f0bf180b0260a5c11494f0a07ac5b1662b67ac400006028a4a7a030e212d5c1a34e00d83c8411dabb53500b6ae10d4b00024c5a45b8d700200cd199201403c0c01e042074100983d01aceb9900460947092f2c40445e8ba18c748180a43e65c80105918420060000c1d7a97daf8602c151494f20814094aba0de84d380360f210476aed4d402dab84352c0009316916e35c1d16800243c6885c2e0634890630001d0275ea5f6c0982a2929e14094a03576794359bb05a5c82c8c2100300180a4018008b29ff2f2344879e8130b58029841942842e17000200ce20060823b45b13f57e080c69120c6795218002981d3075ea490bed7b2f85f8c0581305,
0x10ac00319009bd41316b2dc5c0a396990472440d759313cc49059163002d140500f0300b00f02103a00319009098b714aad37220b0949005a44005390335609cbb8000e4001240091245c4762d220029c819ab04e7e10d84352c0003917c1d86180014c0e85d0680270a6544db1441a0940390001305c40417c0180088ea500ec2f0580700ac058189ee1f21e1ae35836c020de0073a81b0338b51108951e13611641cb68322264d4f4a231186341e0940345d18a8a9524931290105ae148c621d67c1d42510b3581345017c0d0bc8d1a952a83b00014c0e85d0b81860020dc650e31e05384d0f300601c4318335a2d45184e0686dc2d1352dc6251188c31a0706581015a8456b8523188590307a0240cc23ab8334811170f801200176b1b0f6870a486d0d819c1a9ca00412c2a05b284058189ee566054110530ea128be1860005303a1742e6af05000a01e0600a01e26007516a0b1402cc5f1ad2a600c101072da0c88984e2d82d4440750946341c0000e983849905514a3959afa452f4d088010280d8b20650fc6940060e20aa29472d35ac490261ad0345d0083153306b5492160ea81908ad71ca1e80903308eae0cd20445c3e0048005dac6c3da1c2921b43606706a7280104b0a816ca10160627b9598220a6574251d811676489a291185f13300702a148c60002981d0ba1735788a0c318d0706180e0ab0001d17bafa292858598be34a54cb222d2f63d8038002a18395a9055668a16b2d35aab656d94742204054ad742262444a231186341a13403465d1418c3ac000a607429424d59afa4512d0d6a8b5220c4178444cc01ccda585446b42918c134a740b0354e011c198005da9a805b5719c808ce81214e0a0d58270b4acc112222bc0540014c0e85d0b98922f85f05c000c1c5cd5e02d5324154bcb445266c0819b5ae2bc6194e1826345310b088000a60742945cc4aabc6072d4d68b433c019169180740dc0096a,
0x16ae3912801722e0000417512a1d4a6a040020dc1d16a1a8c580786a4a0101038170018c84a84c5c01d4a6a97254b7d5e9e91c6a40780cd54e2740b0354e011c1997d1a46745683825417d359a262c3500c94431a6940d17462a2a40818c524b5d0b20605e9443a8f14560f4e385514e03832800408020fd1fc3fca4c7060e532379453b988eea8ba8950e8530259820ea2205a8f101c1943f1b63343ec91000010014032bf0403a4df90e2ee60cc10862c8000ba8950968a4379a5012368738461ee124002915263800499a4467a49a9a905c000ba8954521bd6d1643f40083e0900da740d200a01e0600f02103a34d59a57098a542a8090003649b8f70923ec8717731a17c952b707c5451583d0020b0b200d14e868018204d80a4d58000e85d4048955a77a947a2929eabcb68322da41ca181b0005d44aa290deb60bb80500c8249c8480a00501f800c641316b2d3248abc941641668dc6d8012c8028078180580781081d0018c80484c5aca3d599292a2adc3f8a325417c5683831a2205a81a2e8c545498c5240416b9c70aa29d0b20605e9443a8f101c3411583d0005303a009c1c255691030345d18a8a9020631491191ec5e8a8ad2092118048000d20e4212d700e010bb8002981d004970bd4255472d32005f881819288400152e8138188048000d20e4211a501a29d0d00300e011360293566180014c0e8024b85ea12aa39699282ee04056ab716458c989e62480a4d580a01e0600f02103a0e16b93342c81817a511440ecc696d20e0c8a181b21c3ec0082c006081360d04560f40014c0e80270709552aa4169a292525440882d3be639049393c4560d9a8c3185cce90dc0dc3248c00500c1202801401a29c1fa1a00601c0226c0526acc30002981d0b85ea5162554b2d32083f8941003be638152e84124e4028480a00500882d46875c0303f4345a8802d23f46d10f21f086a58bc0090001a41c8420180080214a,
0x105e6201386703600095975130b615e94e7ba811020400005d44a87529a4cc081f44b6d015f933036468dd17b2ee6341e10b088b5c130002565d56c09557af743a1880345d07a8a92ee6343318806450c0d83c12842c221b1512000baad812aaf55a94f3e8b01198ba00041159ab904e47d7888d1d22a837123000144ba92523c029120b220c881520010068248f945488478fa000c6426157491772a28baab00a08841385301c194a20191a80004c4917725d5d504b4125101394203eac80c8d400200d5207e1640291201803c0840e800c6426157491772a28baab00a04a4fa0270a60381f944032350008034440031909855d245dca8a2eaac02812425047910a2420c7d1590035484780280657e8240705303e50813a6c0018c84c2ae922a28baab00a04909404d444418868fa5f20031928a56014026ad35aa49d04aac0b40003acd849026502aac47e2284a15e4d609c898320cc6205d8110e60b41f00029e1d52409471a098f902304a4b94e0e125e588088bd174319049f30018381628e574accb092e2c27914d2053f4b00f901117a4e0e50024060030702c51cae9598fe4120449c1ca0046ec1696125c791018730c60ac3585e06004d0c03e36c1d42513611626879a060f40340a0364e000176a6a016d5c0403a06e090f702711a8240063225202028bdd29e5d50f00c00411c198ad2d85282b01619a304258543864f1ae07f0386341a04e0345d18a8a9362a240060e51453d7baf9606a396bafa0e88607194031a0f0858440345d07a8a940e0f90302f4560f44d1710480dc1d27006c050068a7000bb53500b6ae020d8a890018c8948080a2f74a797512a82411825320384979620220b45d0c63a480c400d60c60ac180133e61cc0060e29ebe9802976061d503ae40d4000962bd532ee0f481806e0e80500f59a0781081d392660f4a6c2342dc0c9442ea098121711340ac2c2700a204d0302f000bb53500b,
0x112a1d0a6a2728e51d3b16728a8dcc000d14e9ccd20751e20390d02935688cd482e10c60c0280637e4380d9430642944984908c971540242e22686094f13818804a010d20e421001006099360002ea254a692a0a0a3837a27250024bca505a462c2fa2b07a0000b86407842c2200012a535470712d89d0d201b2860c8528933344a44480a01e09859ab722a388442813d462d6900036c05c2b81c4560f40017512a53425a8e44e7e8fe4863fcbdd7f86f28e024000da1ce4a444a233520b8431831b24dc470b96704d8f601f546964db0170ae0703a8f101c868149ab00a0186dad93825e56ba040a24d0b601a50e92cd280125c00c1326c51098cc683840c0bc0017512a1d0a6bd3246029c4ace0300781081d0018c8a814d0a01bd1422725236cd4a231124a417341610668498a506450c0d90e37e0000500f3ea0156d2200325111693156e454db0170ae070710880ea3c40703f1b651c068a734a48d86b0c3cc0a4d5801006099360002ea254a814d2541414786f44eac9da97925a4306281105ab459db8301403cca0d41ba030ff8d33f4008bc800c64b597012ac1c12cfd1fe55eae5011042468800500f59c0152d0480a064c982370018c96b15029a4a825a8f0de8a1139243f47f9d794706a058ae19d2685b1409ea31683c370293568ac1ea6b344010cc8c30c84986a81928842c222931c6500c683812481817a4b50e268b882406e0e938036000bb53500b6ae6d80b82c00a018132040904782801401a29c0017512a1d0a685125c6341c09225ca71601fa3c081817964234b5c7520e4641d80600212023c5d9c03100448c02d23ea11201473ec478da973192050068a71b81b8149ab57e0980017512a1d0a692b408b484903840c0bcc585f4560f4c69772340980025002e190082d70de42c220e015e3f9021f44203540c94404e19c0d8e911a96c000512565d5d89880203fc43a5d57e098941334f824409a06,
0x14006a80807329a5bd3e1870cc0004c02d5fabfca61500ea60c330fd5ae0016cafd2a25183d2064222b4068be1660cc23a705da9a805b57054ba0000353940092088f0da71852832226058668c11343ccbc98d28c6541d80e0a609d360002eb7a84c28a4061341694c4521c10f150300040399fd4f8b140009805a5311121e2a01d4a303b12eb346605722ecb12802a5d00000b800c6426169af75aabe57f929406a2816b0429a4288312021a4e40705336a4280f94204e235361fc4e68e8748002eab642685121cb10e82ec11a015bfb0623c3204f0002eab656a8519124989410a3343ec8712207e60c750860018c8702d35b2b6c0484c09628c3f0650020fcca00603e5081707042e00c0705303619c8d10a5da9a805b5728c24c9f226300d708a8e2146ba41301935842d96075094940152e800005c6f8322260003a22729a5d44987179c60402a0c2423a8c08e90004b16aad95b6490952910a26509a03308e7280111511e1b40b15c1e053c4d0f30688183d00d0280d9382ed4d402dab82a5d00000b83a06e090f70010061943f1bc04c07ca101b0ce0b83800e0a60011394d2ea24c38a8a05a1315a98040c1e80683409c6b53802a5d00d4e500222a12c2a27d13007ca10162b8170121ee42e00c1000e0a606c3380044e380ba8930e2a286f02d09911d1490a64e7f8728960aa42914a19354184000742965d44c9471ca2582a9fe1484a0308d004e1283a81c1bc51c000740de5384a14c2f20416b8ab1960703a84a04e3f8000740de5384a14c29451c082d7600398ec90147c8a8ed1551e4bec849d82566a0ff0e512c154308d00001d0a714c2942647f01015e3f80015029c530a53dc25c3f8619d6524908003042a01bca4221246634b60922466940092e0060993601a50e92ca3a884c6000ba8950e85346da1a0526ac1f80e1e21d596250216110db0172f28106d94634a004018264d8634b60922464b800175,
0x14560f4c69401c6068ba31515263144a6b344010850e904c36c858441345c4120370749c01b01401a29c1394c11a00176a6a016d5c0402c0005d494a8a2941443a14d23238ca001029c304c683c25cb5c006322525283a14c608b798194e1d26040d38836ac551396e4fc0d02b8101ec3a4c688921a8347502e0e08590c0040ea1289b08b1343cd0307a01a0501b270000bb53500b6ae0201603a06e090f7223118b5c130002ea4a54514a0a21d04994c0204a4c48002945414914829cf5c8682e1d48349494d0e009ca38db2985e90f02a5d00000401804c38086977518000ba929514540a592804e2311196f29a8151f88a1c00bd030132500012414b0ea5dc1394203e6a93600136a00c130650fc038e39470005d494a8a2968003a10d07a09c7488d45617cc518d21a614b99fd32a0ec4e87e36c7c00c0200005d49480829852d1494e4025310307a01a0d02701406c9c0002ed4d402dab8080740dc121ee0005d494808452144388931d213caf8464183a4bb99c236024002ed5701c40420a13c07cf61362780d80a00d14e83c370293565e400175252020a63d0452538950510e81bc8684f2be118ca0062ee5908f19c236024002ed5701c50509e06c050068a741e1b8149ab2f26353e10d09a72c4386a4a0020a611904c040dfa9511a4b8850002ea4a56a8082541455e94c2a0528e0a7006c050068a7000bb53500b6ae0e81b8242e25e48509a182538c6ac56220ec4e87e36c434269cb10e1a92800830e3d8130002ea4a4bb0080a2af4a61507ba51cdfa060f40341a04e0280d9380005da9a805b570740dc121ee3f2020001752525d8040512e4f75eaa290e24350f026128000ba9290101455e94f2146006201a2e82a40818c5248759f35b62a60c850750944d845a23118d70020b221a0280781e042074859ac032ba52802a5d00000414603619c1911304e50440a6c0026d4018260ca1f800175252b5569a8a,
0x1602c098280817a08c129901c24bcb101117a47d019f30018394baba566ae4161650821e41b001552b6c2e0ef006080620bf0a29c0002ed4d402dab8170b0448001295ec8a4a6afb604020389200821e41b0011882fc28a705da9a805b57054ba0000df0fe6282c0cd1a06350992c350410791652d47943e80319e154828f41621814a80a01e0609001e0420753300707c914c28080005d09494f2a49acd10e910ad500103e36c5480013b314000ba5ea29e5d8c284404e870342f234642c378596b05509904352c3406f82a5d01fc001741c053d57176130024a91854360004c0095305c4990682bcbc8d1a952a88151f88a128acc398ec6346d89903e0941d42e84c2a4000ba5ea29eabcc50c21621814a98d1d6130b518912872021a960006d89903e1a0000ba5ea29eabc3a15204e871010040d0614a904352c001791a32a84ec00174bd4abc04abc2ec624761b23f0000048988005c4c28685ce86c00174530af0bb16a2dc5b2009522825494a8005ee5dcb50d00ae13039b5c0005d30714f55ea28990d00ae13039b5c07c4c84386a4a02743f1b60100b00017425253c2892031a2881d95228235c5b81a2e83d4549b15122c43013b1d2164322501a048000174bd453c288085c0b4d571320b23a49da450de42d472663de5a81d8e258e000ba5ea29e021702d355c1d4903582a85f000174010ab95e8981d26687da3a3a0d648b9b158ca242f13611606c33922686c296f96f4462300500f03c0840e82e0e05383182b0487b8001b60106a80f9420304c83980e0a609ca609b1d2098001290ea53d81975214688901394d64281603e0004a4a782c2eab4c2893226459c0080301403c0c01e042074038d817a00094aba5be1302814e5165587a06100135cba8992989c0002ed4d402dab8082a20993600d14e584398630560c009a0707c81817a2b07a0009487529ec0cba8951d26741a81650a9405683840c0bc9505f,
0x1130020b982d0ea5c83d2060261440903308e9c0002ed4d402dab83502c0c4f71760017a80417305a1d4a689315e04c5707906c004018e8322215aa1b601403c0c07403c0840e8071981743a84a3060c889a231188183d01206611d380005da9a805b570100d4e500202a12c2a05b284058189ee04e2bd3e0002525384c0082e60b43a94c17a0414319d02429c141ab2eea284881340c0bc0014e2e60b43a9482982545789f106048538ae02600401a3b46a818178283568ac1e8274382f4a91260d0bc8d195426410d4b00001403c0c02c03c0840e8070081013e13b010588578002e84a4048e000200c038e8322088298cc0ba1d4251691fe1bc859ac09a040bba8a1581789b08b2bc0030714e0a0ee0b9a030ea530a42bd17a668498a521a1496b8ab1be0a9741521126345eb15510340859ac09a0c889a23118578021720d0bc8d19542644ecb104352c000040002e84a40487415e4d4431222dc434702d722e66849b130020b001a001880000b8af1280f00d287332299318002520250f14d448af5822fd5fe1c45e8922d80e10302f31a6280500f0300b00f02103a01c3a8bd62ab5d441890460954ca714d67cd5b028356048538274381a1791a32a84c89d962086a58000081b0684680002e84a4048745785c8048002901884e14f1825c91c80100601d209631642d40d2871c422131800bd402428173406bdd0f15029a8915702c04e7743798a2e0170878d10b0560f129d13400307173406534139dd0de8a426b022e4089010041e209c250685e468caa13227658821a9600002000174252026650bd31a3ac6f82a5d0308e404352c000040bd2d4c61228cf0aa410791051e83403e8b10c0a54001742525dcb12d4428300699720042d0f3965008344b408313e1047695b2cc2d89f8010062841d05c2e01613805114800176a6a016d5c0500f03021c3525002e2dc6b98d2400781081d04000094af64521d0a6afb,
0x1016d5c2c1126200ec5116a31a5287d9e900c4b0d40cf0aa4091f1041e44147a0b10c099803a452763a5ae07813a0080225036c05c739401a0000ba2bd0e82900611d2fe4707c80020ca65ca09d1f4274fd8002504b1692d83f44a8288876b84610409d57e01c0060e514b489584f2e6754dc8060004a3192d25b0b782682009e57c231c5556264dc99c2360255c0714c07a04c2d600a610650a10b85c02c270000bb53500b6ae05c00803388978208ed16c4fd5f82010e2dc6b85114885060000250535dc8085f0bed7e301604c151486f294634758df054ba0b50c239010d4b0001621814a8e002e340001740e85c8048e726410d4b0000d0bc8d1954276000ba5ea2e4024bb0e03c063cd000c00431ccf8120f48181c0925a439c0018d1b40c889a231185f8702033e66d9ae01105acec618170627b8110532bc054002bd0e8534b99400460957e26f6726b8fd002406a78141ed45617cc581105acec110533e60540014d2e624c1607152a39ccd09314a4a44480002e000a6afd5fe024378da0f48199c0b911c4d84581234063c210390120000b8da1ce9b99ba551601c03109c2b0a80189ee046094969572183140600202a5282b0220a60003a14d2e624c821d60120a5c90e04a01f08e80c004010a505602c3e43c00057b7a95d82d1860300111d4a05fc8e0f90f0d70020e91864ecb11b6010380001742523ecd6b4c27a7087c136116138550fb2921b4360671880698a9340688183d01206611d38035394008258540b65080b0313dc6340e0570ea128138bd000bb53500b6ae98d43a880c8940c31722a41a1791a32a89acd10d83426d8be13b010588700002e84a55e0c32805700d31533630c4d29d02c0d538047066674090a70506acc683c216110000e0c1c0214c8de88e5cd5e02d0e8881112247ba2545e89a0561614e81502c0d538051026818178005da9a805b5733a0485382835609c5780817a0009494e,
0x10627b8258540b65095981504414cc681c0ae6d843a1c0ea12944263140134280fb0005d04c1731261c802806242a9585a612de2a91c1d10d819c6433c3248b4279b60180083b0bc1601c02b0160627b8258540b65089385e26c22c008740060807d8071981743a84a1fa198a802b1343ccc183222688c460af10e8715981504414c280002e8260b98930ea134258540b6508e50020f6058189ee566360d08220a609c410685e468c2695416c3400b8720a0000ba5eb10e3380a81214e0a0d58005797acb98951042d8520723a82084a8002e8af4280e010e1400204d148000ba2bdbd42543ea950001d4bb84d018008deb3439c124230c733e5f95015813818804869072108c79a00241e90301315c1dc3606724ec40d99754f279c7f86f2166b0268010e800c100071981743a84a1fa198191132a00ac4d0f30206154a9775149f05605e26c22c9905a086a58000400a02907da030220b59d8c31040c4f70220a65780017457b838b98872184b4118254da680f98c50181ecf011418e67c0907a40c04c570773e01b0339276200043a003040020038cc1fa198191132a00ac4d0f30201302e8750945dcf88174f82b02f13611609daa8685e468d4a81105acec3c09d004580543582a82d8520720005d15ee0ebd62088612d046095369a03e63140607b3c04506399f0241e90301315c1dcf806c0ce49d880010e800c100fb00e3307e86606444ca802b1343cc0804c0ba1d4251773e205d3e0ac0bc4d8458276aa1a1791a352a5500882d6761e04e8022c02a0748b61481c8438002e8af7070080a07451c0aa01403cad09f28a014032bf0901403c8002518c9002b50a0b616a1fa096b5c3b8680b4254d40770aa1f44123e0005d03a9701322d89d87d1483a5ae07813a009281b60005d15ee0e0117a8439611a25a06508301403ce795a13e514028480f20041005c1deb58018982d621c4c8ee09e1045f8514e000176a6a,
0x110250480a3e2ac3d0e200312c154aa8f206200095128132099049411aa4e4ee99e0060fd748072a60540d86701c14c121ee01a1e80c9ac062000954d95324a26789304476480a3e0c20c4004d113203c078070008140300600e0009680300601c0004f02aa3018800492048130310018cc0380c37a31d1808313eba92a1c534e8c43b906322260b5b100026792f0b422ca3c110590c89400a8030400ec5116a1323b82e0ef0822fc28a70000bb53500b6ae1608918d2943ec680282586a0678552048f8820f220a3d0588604cc01d228856a8009359a2008140db0e70fa4ec4385a024000ba03100c0140a8fb24a3f06e80700821c001747700a042b540049ec5116a31a35ccc0b10c09acd11150a06d87387d27621c2d0120005d1138223446d87387d27621c2d0124d61408c2bf00e90000174256054be0685e468caa0e010e0c54a8002e8260091c400c3ec572151ac8ac1eabf0021d00180702a8ec08177514088090a70506ac3790b0889f04881340c0bc2d98510ea54138720005d04c17306276c2783b12e724cc0e439045c7d99d4d66880205036c05c200002e8ac95c0757ba5341104908c0241c842126294c696c0a4000191430d80c426a0605e08c12a994e27cc681b610e6893585002a0880017429c5cc4a8740b624c248f70123649b8a531a0e0490001c0be83a14d012bf46f28f0a42686094f31a0e0490420d2a74f11581385200060e2e6be83a14d04e024ee8df09a6341c0920841a4048461ee1250302f112434292885ae2ac6f8d04466a4583364dc668e71e10006d8439a24ce9ac28015044000ba14e2e62543a2b50622f4000155da9a805b5710ead931a875101912c2a20a0674090a70506ac680002e85cc4a87405a088de00736ed311293d3843e09b08b20e4f8499490da1b0338322264d4b71295a688c4601a50ec549a03440c1e80903308e9c0002ed4d402dab8350180083b0bc1601c02b016,
0x16ae0201d0a1002118aa8f22ac3d0050060300781081d00e104e58605ac054959a811a2582a8270a6038188001284a5690501a25944189f2b65983c09d0049049316916879cb403a4e00d83c8005da9a805b5701000094ad75bab7970a0301012c2316924c10d4b00102ab740382a5d00000405301c0c4001295a4141709220121046f82a5d0000040261d6210ae8812821841898d080118208270a011085800254c143704d14601c000080020b00a84d08c2687994606444c1400e0a607ca101b0ce0b83801935842c18800254c14370930a006943a4b490028030180580781081d00e310c6a8808098c2800060a1b804b035c05409484d09a068ba315152040c62922323d8bd0c431a1340380060a1b981950252134a605025c42818977024228003056065409494c0ea1340280324a3f06e910040000952d35aab656dae02500a0541604a0ba40382001c14c0f94203619c1707001e064d60270820a02210b062000953050dc02023005006484750c813c0fc03a1702a000952d35aab656d92809808008983446230a682d54227401250344010e081f284060038222505180d8670620c8899b6010000950082982604992901eacc0207f34c210ae8812821844a07325cb7880a3e062d247300f2ee048450200100980012a60a1b8a60990827ac021fe1ca2582a8842ba204a09093b04acd40e601e8a8ed1551e41844d94c48c0480d17462a2a4c62891fc51c46831000c143714c1337a83a0200020552401a50e92c900842ba204a09fe1ca185442630140180f02103a1e41b270000bb53500b6ae1608909b2982582a827044060a69285ae01c1005736c634450644a005c2210b062000953050dc020a682835407ca100e0a60c40028a252800498224123549c9dd33c00c1fa1702aba40380e0a606c338243dc1381a20604406943b15302a213181935809c13044062000954d929aa65e70740e24a01000111a05410007,
0x10ea1291188c1343cca30322260801400e0a607ca101b0ce0b83803102e0940012a25024c0483907c041ada1d67c11026800608bdd7eaff60654026ae10125303a023014018c99b021c4c0d780700a00ca98153fe2ccce8d33f42f80687a40c1482103901824036a2627c24c248f70125203109c29e3c0ae0163940083e0230b04d84580033206943a4b170298c68440ea128191134462304d0f3008a20202630b4104130200500382981f28406c3382e0e00c40012a25024c04dea04a3dc2489327c8983688f0126e0bc18e054ba0001cc3681f0002fd0137a8a687144e0b47f82367a8bce6a4b4c60ec0705304e5304da6c0623894404027a7085c88e0125203109c2b078823002406acc118255329c5359f3000be58184d0123830714d0e289d5e02c0b0be0038ba18c728f19900622e4470092901884e14f1e05700030309a0247010629a1c51390455c09ceeaba08c1081c8093705e10fa343e49b047a5600e1302301f2840382980d0f4818098303761ac2f136116728012030b00b41284352c000f99830b21bc3182b0205dc0927c30e1982694603619c220750940c889a23118268798040620018209812613570809bd45302d02343e8d07092f3c60449c0000547794c02c3acaf55d3930b0068cbb151520405c0a631a6314921d67cd6c003045ee5417086e2981d0268b814c6340d17462a2a40818c0baa48558cb1bc001822f72a0b843714c79e118060020f81d85e2121121580b0cd11e1b4e30a55661fc0e2522f20ac60a6c062368003045eebf57fb0309a0270706f0880a00705303e5080d86705c1c00c9ac04e0982210b0621180012a60a104548105ae3786d03222688c460ab196068cab151143085b819358a0c21a960000202081c1ae9e84407509409ca08810a00c42210b09a000953052521182b9b601003c0012a25226049bcf0101049d0832c2215aa0020086d8c88e81a243c1b270000bb53500b,
0x106004c3986305693d4c2070080017d3000ea53ef50093b8c0c1f9610e69c176a6a016d5c21a9600081d1583d0c60ac4d1dc0082a01ca3f0b21302e8751e2038140300203fc0c9440621bc209770240813e0910268181782704a098028002544a14c83e13481d1583d3bc7701f16047e1642605d0ea3c4070280203fc0c9440621bc2097702405c38a7c12204d0302f04e094130050004a8940070723381f29f15a0e09505f31a2205a81a2e8c54548455240416b9c702e8590302f4a21d47880e0500c51583d04e094130390004a89407400a38d4800102a9b0780cd54e678018b40f02740125045a0581aa7008e0cc002ed4d402dab97d1a46745683825417dae00536c40c0218d1102d40d17462a2a40818c040a496ba1640c0bd288751e28ac1e82704a71c1300e0500c40012a2501d2f5039046215aa00253e0800e07f0002557b87429e8a70728a55c01402848028b54cf00307e01d0d0154d80a4d580d14e064a202704a098188002544a1698283449ac0060e5140b15e0231b64cc1880012a5341022100e0993d89762c019720033303918a1964c01789b08b3a645cbb1db6581d4252500826d80b8390464381000e0a607ca101b0ce0b8380310004a89409304a600db0a864a9291680c0041d85e21211288c4605602c3346089a1e612c2a1c32784d845ab307c1fc0e25214c2e00d1951102a4bca6c31848c2682843a1d42531504a1041302001c14c0f94205c1c01c94603619c188322260009512812653011b1600c941108070981743a84a5c800c2c86f36c08d019834462301f06b020518191132ee0493e0ac0bc4d84590e03619c188006084a04c09309a020a607504a8183d00d4ac01c2605d0ea129160a803e5080705306204c181e407c4503182b1343cc3585e26c22c0009309a1d4a7904bd608d0307a01a9580384c0ba8b0540130607901f07b22818c1586b0bc4d8458102ee0493e02630e19811841,
0x100214053855084204a080406200095000034a1d8aa485ae0280301803c0840e807188024000080586346d03222688c460270400042128804498c0d80025426002075658940209b60101081104a04e0800d800254260040011e038ca70cd54e0581aa7008e0ccbe8d233a2b41c12a0be08d8b20931a5900d17462a2a40818c5248590302f4a21d47880e0ca8ac1e8862446080301d04207803800008bb4352504d402dab87e002534941b6010b5c110154d80c41380f0501080012a1305300d92e5aebc05103b4560f41e04131a6940082c02a9b01882604a630800ec02440c110040101081381b0004a84c14c0120a00817a2323d96b82200e1080012a298539140261645b40401a2e83d45482251258c008154d80c4050060300b00f02103a01c21000254890048955a6a3ca7825188068ba315152040c62925ae8759f35b31a088220410ea128191134462304d0f3012000160040101080012a2980244981b14601c0705303619c170700620040a8001c0024280930980240814603619c188322265dc200251581789b08b04e0153e0090841bd02a3f0820480012a0ea0883d2060261440780d0280d9380005da9a805b570740dc121ee03001c111b601009c02a7c0121bd02a3f082048210310004a83a80804a0407f8192880c4bb81204024409a0605e0003abdd2905384a8051a8c58030590d4940040192880050f00700a034538293560c009a0605e2006b22b07a055360271e6268850310004a43abdd13053c049e62620280301803c0840e9245a454403800010004160150004a4262d65b8acd5c80900a030011e012023c5d9f43489d0248f70125203109c4ee59c121711340fc0099e0069e4d99b131c0a9740003be1302e8751e2038140ec02a9b02c81105a47d018730080c0081770240813e0910268d47f8192880c43784140c0bd1583d04e094132501500e41f0050004a894042012000dc1783a480c400d6,
0x1020631491ba2f692401ad702401c000002980103b23241c3a8b229f4203540c9440180244808f1760380880b00c47c040c9028034538dc0dc0a4d580f062010000000e8531148030060140014c0ea048b889a05618c120372967480088f1760380880b00c47c040c9028034538dc0dc0a4d5827024008000040620003a94f00a7b41486e1b88ac6b0802b2004a58370487b86480537c2780f9420620100000b0001d4a78930248183d00d0280101881306082c000000ea53c49bae00a22c9b05e1580401380525c1d0021770249f0010002981d4a700326c1785601011609c0292e0e80100b1770249f00100303a0000480a0f409c0100a40c04c1800301a0506481b0000101880001253c0e9ed0521b86e22b46a1d1a40ad2b2004a58370487b8df09e03e508138020140c40200001600c0000929eacc0d9711340ac3182406e52ce900111e2ec070110160188f808192050068a746a0083a20605e8ac1e8030000101880001253c4a80a034b3c0ab15152040c60165246e8bda49036b5c038000000243a0030ec8c9070ea2c8a7ceb8030325100500c012240478bb01c0440580623e0206481401a29c6e06e0526ac07816062010000000121d11481b38c038528322265e4c681804e0080014c0e88a44a00f4567b4149112101b86e15900252c1b8243dc3240a00f37c2780f94206202c000040008a4498710308acf6829222420370dc2b2004a58370487b86481401e6f84f01f2840c405804234b5c0380031a1006d03222688c460270040800000929a0590307a01a0c41a04e00024d148715ae03d0180b002000828083800200000056a0388c0000080001680b23c0101880024a028468310080004c802004004001070120b4008000560180500601e038058090008080a97300e0000020101eae4038000007fc071f700e000001fd0167d8038000007ec04988008000188007620215f807000000280044800000060f,
0x122e000020010000004b8060060011280031a008000000e80041d80500200253003030004018000e20080e0020120003780023402003804000001140010ea004002f6012330028020005440404a0060026500109e00403000000b480285700c010003cf00409c01005000248019b60060280028b00c0800200012a0140b8040017ac0181a59e0558a8a9]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_5 : ¬ FormulaSat F_5 :=
  checkW2_sound F_5 c_K_5 11 c_Sw_5 (by decide +kernel)

theorem f_3_eq : (fun x : Fin 3 → Bool => f_2 (insertBit ⟨0, by omega⟩ false x)) = f_3 := by
  funext x
  revert x
  decide +kernel
theorem f_5_eq : (fun x : Fin 3 → Bool => f_4 (insertBit ⟨0, by omega⟩ false x)) = f_5 := by
  funext x
  revert x
  decide +kernel
theorem f_2_eq : (fun x : Fin 4 → Bool => f_1 (insertBit ⟨0, by omega⟩ false x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem f_4_eq : (fun x : Fin 4 → Bool => f_1 (insertBit ⟨0, by omega⟩ true x)) = f_4 := by
  funext x
  revert x
  decide +kernel
theorem f_1_eq : (fun x : Fin 5 → Bool => f_0 (insertBit ⟨0, by omega⟩ true x)) = f_1 := by
  funext x
  revert x
  decide +kernel

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 3 f_3 t → 6 ≤ t :=
  LinkN.size_of_unsat2 3 5 f_3 (List.range (2 ^ 3)) (fun _ h => List.mem_range.1 h) unsat_3
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 f_2 t → 7 ≤ t := by
  exact size_ge_add_one_of_restrict f_2 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (1 : ℕ).testBit k.val), (fun k : Fin 3 => (0 : ℕ).testBit k.val), by decide⟩
    6 (by rw [f_3_eq]; exact lower_3)
theorem lower_5 : ∀ t : ℕ, HasCircuitSize 3 f_5 t → 6 ≤ t :=
  LinkN.size_of_unsat2 3 5 f_5 (List.range (2 ^ 3)) (fun _ h => List.mem_range.1 h) unsat_5
theorem lower_4 : ∀ t : ℕ, HasCircuitSize 4 f_4 t → 7 ≤ t := by
  exact size_ge_add_one_of_restrict f_4 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 3 => (2 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (2 : ℕ).testBit k.val), (fun k : Fin 3 => (0 : ℕ).testBit k.val), by decide⟩
    6 (by rw [f_5_eq]; exact lower_5)
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 f_1 t → 9 ≤ t := by
  exact size_ge_add_two_of_restrict f_1 ⟨0, by omega⟩
    ⟨(fun k : Fin 4 => (1 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (1 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (4 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    7
    (by rw [f_2_eq]; intro t ht; have := lower_2 t ht; omega)
    (by rw [f_4_eq]; intro t ht; have := lower_4 t ht; omega)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 f_0 t → 10 ≤ t := by
  exact size_ge_add_one_of_restrict f_0 ⟨0, by omega⟩ true
    ⟨(fun k : Fin 5 => (19 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (2 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    9 (by rw [f_1_eq]; exact lower_1)

end PEqualNP.Outside.V_meta_126626__k10.Helpers

theorem PEqualNP.Outside.V_meta_126626__k10 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6150303351514909903 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6150303351514909903 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126626__k10.Helpers.upperHalf, PEqualNP.Outside.V_meta_126626__k10.Helpers.lower_0⟩
