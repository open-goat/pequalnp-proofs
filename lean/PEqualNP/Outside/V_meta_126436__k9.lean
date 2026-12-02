import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_126436__k9.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 6 → Bool) : Bool := (11570733239179083795 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 5 → Bool) : Bool := (3381248257 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 4 → Bool) : Bool := (51649 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 3 → Bool) : Bool := (193 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 3 → Bool) : Bool := (201 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [3, 9]⟩, ⟨.not, [11]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [12, 13]⟩], 14⟩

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
0x1d080000006c0000000d00033f9ece800009f0000338000048f3722006687200cc80330006bc872e4d1c6580074004832a004f65326000000325910047c8200c863f1c0000000018d6b003180000003178a0017c00000000000000000000148f0000000002763a000047000000000000000000000238de24000000001aa0000061391a00000000000350005e07621a7878c930e69b003493400c300001850000000000000000000000309180060c00000060a2f8100003017f00000000000002fc00002653116be8000000001c92f15be5ec0000001c5a2004b5ea2913005e52b78bbdd80000000000000000000000005d401744a24ee600005cae370b7802dcd089000e000b6a48df116790000ce1f92c946e005b2d76a000000000003340000005a6d00000442ce000024401660043eca0000592c76200240010e13d861b60afd78000000574000000000000000002b90c00330000000000000085898015b00428000000000015a0032c0000000000000478899509000021030000011c1b4692400371b41c00c9002306b062ec1609030000000c8810bd8e8b000000000000d2b2c6000000158abc06acc5000018955800faa88a00000000000002a75200001ff517f3f5f8c30000184892e068b688005429e87608b8b48600214014ea6d30000000000000000000000000000014ba530292fb000000000005200000a3afd7c8400518b2bd2c1b68a005e2edf4f90051287420000000000050574b900501f06c9f801eef6002e1ea2d9f15c9056004f56ef47984c1a17008400e09010140c16,
0x1004ec000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ee00000000000002d800000000000000000000000000000002abc7ecf09d7d4000041bbcd654298000000fa003e60000208d43d00003e539f8ad48e00000000000000004281f87bfdded773b5d8b43480001ecf5803d5e9007a00000000000000002ce70803f9f8d0673e9f0ccb258f9fcde5000000000000803e1919cdccab0f22bc000000000007b323ad5d369af8dd5e22978479e0efab4a2e92877a680feef73b6000076bb3d8eb80001d6060202533002b0080305000002cea803a8000000001d3000000000e9000000000003a3d0000000132000039e00007380000000039a00e600001cbe50000000e4f238fc623000007a0000000e815f1400000000000005580001c400000f2aae1800000098800001e229e00000000038400e0b9f8000000004a00000a852e6000000011000003a0b72800003b00000480000000643a7200001bfdf2a660a897cb80000000037a00006f377ba0000000a79680372003bee001b7226d9c72c000000000006d76800000014c0000389c20095b83664f004a94a760037d492951800c6ded900362153a80360000037650a2000000000000000000000000000000035e000000001ae6e6b759ab6d8000000000000000006a80000006a4c443001864e00006a24c2850c94c0a0000034e006d0009c000000062420e0034c00d2e9346009200000000000000000000344d9,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000797eff4000000000000000000000000000000000000000000001f99e0000000000000000fc0000000000000000000000000]

noncomputable def c_K_3 : List Nat := unpack 9 c_Kw_3

def c_Sw_3 : List Nat := [
0x100c01c190af15c038004a815e5f8bc9530185e0bb9762ea0010798070850c7a99a2cc0200106315a0025400840c00cac93501000875135268002540082ae5080a99232200003008554d510094102c58cb1161000571aa93c0104f05b0f30002c9559040026dc221092620e4821c60001b88b9030026dc141073900e4819c60001b88a9020026dc0510638e0e4811c60001b88992f000704130d125e1e4e605c20840c810230024e0c70403366dc189c600083d7ea0023868c23bba7786f8e02522804644601038e208001c11dc1a8298521a60008e3bc37c700e106f2700102a0e915023c229cc146234081c70407eccd8005fabc08e91f01050ca11410002c95c0f2010008a01a12ac6e0ad9c33947c49c01501247c870162ca5a47e8df11c090e41a439c00c790c70b628c0793338a5fcbd0de11a040e397e1c40b8979531124ac851302620102a0e937a23c229cc0407eccd80023ae9cb20f4332020010632705a40a80923e590004a8406814021592ca6582a8080043a89a815012358b280095080d028042ae5a40b16b2d45a40015c6c4738091891644dce6800098670cf19a1f2714591cd0246245600f2661400004c1e43d0ce19e1e066a548f21e4714401ef3dc7b4f61fb3e0734001c6336760e680034a624eb9cd0003ec999d639a000258e906c040e38003823a42883b0a6148009b703a270988310963c8e29e23c27800713331266ce30009da7341a81038e000e08e91667acf49fb0a466c009b7052350e40310e4718004ed37e6241202f000704748683d47a0f39fb390004db81c1a671c55189396002769bd33674ccd8004e8730e919b0009c8e59d1336001389ca3a066c0026f2624c4cd8004da724e699b0009ace41cc336001349c739266c0026638c770fd800392714ed9fb00047ce09da3f6000369b73a87ec0040a336738cd82b01c714e5131382764e79b73aa72c500ab266774e41c738c002879fb,
0x10fc1fc3e9cd0003e48c06e29e1386081a014000e08203f640c8112f02e070e39752ec2683904b1a453c9400d3367143f07f0fa734000f9230eecbb8542d2000269183786f8e01c40de5d81a03938c004db800382080fd99b206408978004441a88c06e2ea4148c0ee074718003bb2321bcb58250884c4009b70007048190225e5a4001bc37c700e222b2381a08c16a0007044106a0a6148001bc37c700e211c2301bcb481f1de7143f07f0fa7340600b03c060191de0003e46a92301802c0f81e0300c8ef8b50100083d0b81ae3300b00326a5080d9232ca3047f0a50440a4e40c31de03c998890ec04c0e9312d41680c87502e070e399b0b65a4004a84001ad22a0240c8210500334649037124178030059360c82bc0316b2ea014088b200e038004a840482057a2544e8ac150d416a24cd58fa16a0025420815e8ac6a02719e5d40600b0dc440920573c62b8004ca404894150271a25ac030be0ae698419a700035912a271a8094590850280107480f2662c8e680048a68c790f40903d82616a0b258c0a0041d2598438b239a5882701703871c1102939004c0e9313360200107a17035c660160064d4a101b246594004a84001ad22a0240c828019a35e05a40793307a10c0981d2623ec70022052720cd8000d63c07c0f60925980a89d20868cd11ce0063c80102b34a0010020e2ca03c998c005a001000f01f03c97796304e160388a403e5841f86e0de4446b0902a60440703e12424c4f0f702a2745b1a02443d8ad8d00c4604db0981c201074814180048c48670cc1f03d9cd000918264a84009150124840c9310515b15e3dcb10060d20f00281109a5580383000132911b762f05e8690d42c20187c8f8000358690d459a5580288109a2e81800005088dbb17c1a654c5f06100c01c348050846a8490300942d40f00c016038ab1530012a0ad8af4468a91317e2b6018038643ec2d40c00e0012a0ad8af2fc5ecab0b5,
0x1072060558420901181c8f50d62402e12121e054398550100083d02b06e30c000f6404020e11a04468985715b0dc0c89916c08c0ac1b86e07e30c000f6404708d01790b80300581e1561082302b07230c000f600c020e11a0446899ac2b1564818bd178090160138050c033ccb8f4060584559722e6674b401524243ca99ac07c5045b13c2de5c41c8f61ee2401f86e2b6058018ad2840ac1b80040402111a2444c8a85783b0c25186b01f2c20387416e2e054c2103e3204109f0921262780a9220000180422344cac5593582fe5e1030390b258c0a0041d2598438c10fa5880b81c1700341184801471c11029390328731c90260749899b1962a4e500129c6dc1c85c2820248213c38c058018ad2841f8040020762d43f80023230c0a08501e4cc3e85b0900280c85a01a08c020b81d21d40b81c38e004a71b7072170a08090fc4100113c0060ece319b000465788c101e4cc3e85b0900280c85a09c05c0e1c718429411029390004a71b7072170a08090fc4100113c0060ece319b000464268b802c00c3d07e0c63a81d8002322c45a8cc1ae2e0658a93940589a8ca1cc7240a8730aa120051c7002538db8390b8504048f327800ce31340fc0ec0011915a1fc0405608e1302400a38e0b01c108050720009f536e0a88601b1e40081d9cc0004640487e0101582384c090028e382c070420141c80020e8e31b70544300d8f2398504049040044f00183b0b83b8bb0001f21f40413f3382d46084e02e0707f0a50440a4e40c30ec04c0e8ef38a48c2a87302a06c790022ca64c9203b20a0341199b090028e38ca1cc724ad04426232c549ca002538db83938c5d80918926e1fc3f07d39a0007cb101dc594c316b1dc580229cc0004643794e1165385105d2ee66c1d1c60007042a1c50fc1fc3e9cd06c0d4081c705e090e414f0003e48c1760ec30cb50681663ac7680038240c8112f0407ec0981d262004db8312ee718cd9c5,
0x148a1182f83f1242b8278e808c001119c24548c501cca3403d8bd22415e09c5e1362c21280600b00088e6517a448350bf17815c210b29410120e48200227800c3a01f01802c0f03215e0007b2233848a918a03994680bd224950118030071021a41e0051422500d8f22820248200227800c1f0ae1404404905f122118618001ec88ce122a46280e651a02f4892540d415e584a98004473281417a1a85f0bc37615c36c7d00600e2bc570050220c0368004468aa650d404c5e449061106018038af15c014089ae2e842ce105e14c400e50300da2ac1302a3981f87887d01c5f00d8f22824100113c0060ac1b8950246244b8211ca088709c80026dc001c12064089789202610c1e91e1500b8cd9132245d461893000ef07b0f533c471dd8497341a9cca0216a018038810d20f0028420c033c5089401802c2509d00088d18cca2f48986a20541c5e0558050c22f82104d17458418000447328bd2261a85e1bb09d1d87ec9c00038230c3504b0a61c82909a000ef08e3bb0de24ca40db04a1dc9880136e000e09032044bc0303c07e3380281109a558038640300c0249751860008e06a787328bd86e0fc1186689d2081240c00e0fe098151cc0026dc001c118640c8112f2704702585c31a06c790980246248a8380580200102b06e1582384c0fc001de0f6334670cf11c776e6835399786f250139c124018038810943344e9040d20f0028420c033c508940363c8010461860e4070001ed2a0049c240a8c4d017844c5e83f80c01607cfa01e001328049782f43541c81f04e1600600b03c0382405c13c1ac1c9200580543985501018c0b06e2840ecba871130048c489504a1dc9880136e000e08c32064089793823812c8c1412080089e0030560dc003bc1ec668ce19e238eedcd06a732f0d0139c0101f8a981112424cb080e07c118618001ed2a1001c234088cbc2082f4350240462221bc6181801c0007b4a83846810217b,
0x114017c4897b1422500d8f22820248200227800c560950246248991215c1f81d97504a1dc988f112c068721c70fa1441302a398004db800382080fd99b18640c8112f0003d4cf06a77ae6dccbc30dc1542f83f12400111cca4488a86a1790760041d91f05c1745102d36e0700b84e03203c9987d0b871c550d525a154cd9cb0003d87804d0dc0041d91f18c1682e8a20b26dc3c05e372554cd9ca000134340f30b803c9987d066560000f61e0be82a88b1a45a41d1c60007046186a09614c390521340002691c7761bc1d80112626cd90872c8610f905d144214db81d0261d8449311ce1007188a07666ce60001ec120788423103248d082000704470df18430c3509c23a4ac448533140bc121c80026dc210aa1aa6ec628041d266ce58001ec1207884c07615c1380600e0603203c07e338028a00c01bc1804905634c0e0c23c8734be9b32a246ce01c93044b06205e0f00941d90b1527282a8510340841a02301a050429c6000704100103f666c619090884c483828390418051c70003d87884c08e1ac210050c220c2109f0d80189d0412ac01c9d9f90fa00078a23994891131a20aa298621660fa1783c1ca3360007b06b092120040b71723608b9830580e08a8972820248200227800c560950e0001119a144c8b0d183b08029c4c87904c1fc761fb0420a0e400038240c8112f398004b48d423437c4e11d1c4458020e91ba1c00918930e30cdb83101a718cd8000986f07b2f2334670cf11c4893291197a4488a8d002b03e09c2c00c016078241412084f02e09e0d605439855010008318160061b8a102b06e0ec5a8af0003da652232f4891151a03848991887f0580e03f82b06e1700413d0ac11c260001ec5e8d01c244c8c50100916a1c4579751d87ec12877262098151cc0026dc3f0130860f42880038230c8190225e24c091892282d44d85d3365983e8621480107481405a194588b039a000260f048c3d87a91c,
0x10b266c0e1c71a80a4e409c03a4c4020e93f403c9987d060108240009943547b04c0d60641a02b0d07ec7e0b0162194e681804a110989140b82580d00a38e3c43e80e09e0f01180d0280b4020e9090160cd9c60aa000e091f05c064619032044bc2304b0660007a8301560983c84014e614e603816e0205c8d822e4b08005e0f07283599f3006d41e81303a06c791410124100113c0062b0158683f63f0580b10ca734298300420a0e403b06808c0681405a010748480b066ce3051034028e38250884c42a80038247c1701918640c8112f08c12c198001ea3501e05704e068051c700c0f01f8ce00a044300210507202095600e1909916d0de0d01180d0280b4020e9090160cd9c60aa000e091f05c064619032044bc2304b0660007a8d42f60c02b82700c01c3203c076014088600de0c02485301c14043025088068051c70420a0e405c1100d01180d0280b4020e90860f40981d26266ce30550007048f82e03230c8190225e118258330003d47b85804e1600d00a38e154001c123e0b80c8c3206408978460960cc0f80c0160780c03201c13c000f54043542e06e0cc734f98c50660007a84d096014138581100446d14a1fe1045d85310c1f8288250ee04c2183d2621c4520210a40107481405a048c48670b83141980d062718009b70ca1380c8170962c4581cd000704101fb33640c8112f2ea30c000f50d41b82a83e13a2b81d8004473290017a454891130d40a63844c0c9044394e419b0001a48d849346c54290550ca7349486205a034189c602610c1e80425a0cc6a8aa396004db8e91460644d99b0003d43506e77a12c020e9378630c595c38872c5189b2322304100038247c170191860d81a81038e0bc121c8336000262fb1ea1bc2308b1a45a41d1c60007046186a09614c390521341742a86539a05c9484623e0b80c86202610c1e8041d20501699b0003d8260f01ea1a92285c00c01c4084a19a1a41e005,
0x12841409c8001ee1ac2683b32a4380b00315a5080a80932811c004a801080c5783902c00c3d0632840025400816209c040560982203a81703871c5c8d82ae2982f0783940b01c1501c0088149c82820248200227800c280c00c434006823068718cd8041d209c091890ce1983e07b39a0008d8f70d68882603200c510168ba1f23e0004ca59a0ac069b01a008c1a1c63360008d86b34611d110271326f8020e925c40420079002060db82a04c730cd81231219c9c9410124100113c006140b294301649c0281e35e3700c8660f81ece680099446c7ba3003e2c80388c02071c648243900b4004ca236094378180e8064158180013288d82b03c0180382d29a530a5800994b680c80600e0b45e05704e068051c7106184108283900026511b0561ac0c0a7132048c48670cc1f03d9cd00838c638400f23a42195429236cb50681663ac768201e07ec1502639830c1e81303a4c415874108594a08090724100113c00613c0f80c0160780c03203266c004ca1aa0b4a285b23e31cb283d24a0b86c8bb2820241c9040044f00184f0a8000e08c306c0d4178243900280803338e07c0600b03c060190009943548d0190761c06c8bb168200fd80f2661f41803c0007046183606a040e382f0487201982b0e8210b29410120e48200227800c2781f01802c0f018064064168009943547b03d23e3182d00023a3cc1e08231e478cd80038223c5408a084114e60c306c0d4081c705e090e40004603d837b991e20ec001c10407eccd8c3206408978002341b8198a63743102106e0013286a8f609a0b4001c10407eccd8c32064089784505a730002234481326506a2340b8020e91ba1c06403a38c3784b0b41007ec3e88d02071c009b7054730001c118657caf15d00132911a240981a88d31e05a004781b7054098e60000568c03511b0562643a08403e0300581e14e500b28c62820241c8320304100113c00613c100100147ec06814,
0x100e0b45f9ad22c388851302622f4d4097254238020e91ba1c06403a38c1b09282e1b20ac2a00a00a0446e0191a25905a0803f6000e08c306c0d4081c705e090e40330021f4018009940205900712c37846897254238020541d26c44316528602c938191a2590010c80747185a0803f6000e08c306c0d4081c705e090e40330021f416800994094018a811423c229cc08403c9987d0600f0001c11860d81a81038e0bc121c80660008d0f60040d0010030dc108240150120026511b002228718401ce730009b73361b80a8022ea30c0400099446c350091b806486845398014780110300026511b0de0200480d0467181102939066c079330fa0c0210480003d8263100d600c0300705a2fc6d16a0d02cc758ed0407eccd8c317a498108283901b04f81a01471c0083a116718db80c00a078088410560026511b09888c0100600e4ec9d05208403c9987d02a0c00480d062718110e50422ac1302a3980e0160080ac11c2601b1e45041b8910be4100113c0063a01f0ae0920b43684d39066c3609f03404c0281e0221041580099446c262230d2030020e91c03ec0a05900013122a481e6024a39a92b26fc8d9b42a47240300705a7e0fb8123121c4460a42f2188020e90281640683138c798f29cd01802c250490da1340281e0221041580f2661f4180870120540b8e438e66c004ca2361311186962604c2107501e4cc3e8300b40007b2465e2024720170ea2200d05f1221302380816e0b01c0ab042148020e925c404200e70246243392810c034189c63361983e07b39a0b40d8f22820248200227800c2803e01802c250490da1340281e0221041597518671c0084521a07ce61b70260026511b1ee0540300705a2fc6d0250884c45e9260420a0e406c13e068051c700a078088410560c81d80099446c7b86b0260580189033059ccf06b1fe1d80981d262054049200580200102707216c2701703871c7e8a50440a4e419b,
0x80200200c000000a0000000f700614404000236004070080012a000006]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW2_sound F_3 c_K_3 11 c_Sw_3 (by decide +kernel)
def F_4 : List (List Nat) := LinkN.enc2 3 4 (LinkN.rowFun 3 f_4) (List.range (2 ^ 3))

def c_Kw_4 : List Nat := [
0x100000000000000018dc662c0000000000000000031400006240000006212187c3000000084e170800c1e080181002e8000034e02fe0000002fd7d00000577c00000010883c18000082800000000000017b00410000000000000000000000d000000000005e80000005e5720000002f17700000002200000000000002ec00000580000000000000005d400680c40d70000023cce8e000e20400ba235188b000000000000000000005cc0000000000000002dd150100402e57100000000000000000000224cd70b7bfd6d6e005b56a00003f800fd001946eb4322210e63005b000fc59bec016bb55a400000000001680000000fa7c802ce000059801657c3dc00b2b23d800000058ec561b00000000afac56000003d6bd5d002bc015c0056eb400000000000000000000003d00159003ceb0000055ead55002180154202b90a00000000084003c9e200a9800000000002a43f0000000000000000003106c0036000a80000000000151a83c15a0000000000030885deee00000522000001064976a080025120a000ac00204c000558d468330053c005f763ac00ea0053800aa00201d200000000000a6d30000000001d14b73b98bc5d0052a9348000028f4600001cb453fd1152a80000090e42e1f94ee30050dc47d3e385c0df0029800a53d96c000000378014200000000000374014100168b2a400500013f6e36c000000160f457004f9464723368013d9e11544a1004ee74d900001b139004e00000004de6c000000001350035e68560000266d6992813ed56a07c1844008080e15018183412,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007b7d800000000000f58000000000000000007a80000000000000007a401e8000000000194c0f2784e4bc00002af9c863e1e800009b1e1dca8000000000000079a5cd3f294c0000000000000000001431f278fc5e10000001e0ef80001deee803b9db007680000000000000004b7b21e0e87076763a9d3b12ceb80000000000000000026a572a949cce471694a24e00000000126eb757a925e9f49a3d129740a2231814032d09273e463ae773798000072f95c9e400001c7070245e00007182e04028000099e280388000000001c3000000000e100000000000245c1007000000df8000000006f80000000037a00de00001bbdd0000000dcee36fb62100000700000000cf4c13c00000000000006733401b500002423900000000037ed0000f0448000006600001b30000000cb6500022000009c291f00000000b00000261000000002e00000dc00000005a266480000008f47590c78e46c0000000012e000000000000000365b1000036000276bf5c966300234c5626b400000000000000000186000025584008cb04002c006b356c0002fd29185f000da6c8bea89a4c8b0000000d4ea12600000000000d3e9b4ba4000000000d180001a2d080001a08a802299f5ee78019d00000000089c48019ccde68d711ccc421f98cbaf32c92cac380000ca64d230d86001760000000004b35003240085928820000647200000428018f000031c00,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f98000000000000000000000000000000000000000000000000000f97c7e000000000000004c7dfee00000000000000000000000009e4e8000000000000000000000000000000000000000000]

noncomputable def c_K_4 : List Nat := unpack 9 c_Kw_4

def c_Sw_4 : List Nat := [
0x115c2a4009222f422c4608a2661fc4b08309c6e8540e9238214209bb00a0c4680c0172180081b70127ccbb0004884765415b18804469803008424570a92103cc3f0012445e84588c1144cca18e812c20c271ba00a0c468093188208051b60127ccbb0a70009108eca82b6bcc5c81424a4c8c085530a3cc3f0111a600c020b91e416c009222f40c4049f32ec22c4608a2661f4530a70009108eca82b6bcd788c400a26c681160f81a04f8c41cc6309b01425a564ad0d22b62b83086e372024f99760009108e8b22b63dc048d302800c9b98d2986bca89b42424b4690110082e4790432b05703f0c00c0040db90a2580586985e0b624c009222f45c47e8be104028db1702323a86385d0b83103086e372014188d023a214209bb0127ccbb00023ae9c9993330e050019d51a45700880417255c004a8406814021592b060c6a81400675092011008420ac00095080d028042ae570218f42ba5700015c6c44b00f174258760ba800098670cf19a1f25e89617503c5d0278012440600004c1e43d0ce19e1e066a548d3002488178180723a86385d0b83103086e372014188d023a34c42841376024f99760004766597903c5d01104f0722304588a00132dd30d31a66cc181e33c4784f01f33c85d4001c62ec724ba80034a5d0e41750003ec911c72ea000258d0048028db00035c3402885007a0f00119401c5e4dc8ca2ec34cd99d13a073c1c9222e8628dc0009da5d41180a36c000d70d03be774ed9f30786280119404c5d4db82c0cc6d4004ed37e5d00801f0006b8681de3b8768ec9f336e008ca0122e86d86697a374002769bd31470cc50004e86ece118a0009c8dd1c1314001389212426280026f3726f8c50004d86e0de98a0009acdb9bc314001349b63726280026636a734f98003926cce61f300047cd71cb3e6000369943887cc0040a3146fcc50980726d4dd121366728e01ae38c6ecca1c5244738dc1b736c002879f3,
0x12500bc000f91aa39c0580d1f00d4038f42261607384d018038dc96021a1142382b02a048db1760320b8708d10ee5e80e01d0365d49382f0003e4358d11c802c068f806a01c7a0f5330158720c2042098db96622628c7384d018038dc9760320b8709260ee5e80e01d0365d4178001f21ac678d300c020528f30f41684908c01a0bc4209729c320150ce376008658ef1a66e0ca0ea1e85d8bd01c03a06cba8001f20947084808e0ac0a8122f40700e81b2ea000d70091e47ccbb02900e6e41401336e09c079b61c20007c9181e845ca10dd02e0b0da8021e4650bb17a0380740d9750003e48c06a1c219c5e8e116e200169b50a8000d70312f40700e81b2ea0901180a36c07c081b72ec0007c9180de3c8088783121242012c02c2280185015a104dd8023283a8648ac3700007c82540c464698d30100bc2382b02a0484080f36c3906102104c6dcbb17a0380740d9750003e4129190d63a8011e62ee5e0d61483344f8ca0c91583a87908d0cc2385b86717a3842504402405415847120118bd01c03a06cba97636c6e0000f904a34c7980035c0c42a04207a0f06e80009a888de1be380710351181e4000d70093e65d82f8340660c8129b5004650002220d4460370dd29a68cb515219802c06872216128220710e00bc6e91a208334dd0021963bcdc19402405415847120118db1762f40700e81b2ea0007c8251a681c8c8ea0e402c069651ee3d8890060104fc6d8da2220026522805481c138d800c2882b8451201585d8001ac8950122704a34c009222f43806f8de0d80146804c000668ce19e7309147b04c1a41b03d80513434026000400681cc2451ee31c0104e1e26906e9ba32801c0d0bc0b26e4000d32361a0138b90225f8be80000caa9aa0084022b80596b1f62c87d00030083dc208c07e0dc6386f0545d8dd8005fa68c2386b236948458142744e46c000164ae04501424a35cc70d80803d02f0111a600c02109,
0x1018038bb0f933a1640d007372008ca0250be128221b513a2700d8009941b86997f04a6888d88509a3981d175000685262081ee20c6912b2ea0ec00922036000780f233c66922b981ec1dc0f1740e81ccba80124406c270003443c07919e3400bc1783b000688cf1a01ea138009220ea5d4f689d13806c004ca1a65fcd119f082078ba1d7256758ba800344680260f505e2b0380711482ec2b8410320b8178009940a837831086058620ab05a6d4ac15c0b66ac009220fe2584184e3741742e1ad1126702c0610dc6e4028311a02f85a0822c61244500319e02c7a99611803449037266148181f30006b80e02404607c081b71d8240228060ac2ec560470ee2640401d0146d80d81905c0bc004ca0541bc690410287946209e0d01f08b0ab05a6d49c18f1520049107f1d02584184e3743a48e0850826ec028311a0460328600221242012c02c228018983222300689206e4cc290303e6000d701c04808c051b603e3b8081b70360026506f04a5e0bd2db44c2b00307a0b40006b0d41a4b684c8371242c82d006010074689330a40c0f980035c0701202303e040db8ec32457c0c82e05e028db01b0013281506f1a45ec3b80601007493926001328150d22f211c0580d1324a894928001328150d503a2640580d1f62c87d1a800c0205207a0b469c1b9330a40c0f980035c070120230146d80f81036e0740d8009940a83782705e2640580d2d06947884e3743dc7b11200c0205c82505a6d46d8da222540659b80013281506f04e46c0e8110f001024840258058450030a02b4209bb0001bc8c81c0221e0020490804b00b08a00614056841376008ca0ea08e3d0000f9036360a48c3170328bb0ac1926e07a0190ee5e80e01d0365d41702f1c20007c86908e5844080f1e843423047056054091b62ec064170e1016034390772f40700e81b2ea1c4380060100bc738e41a60007c86b1d42643b97a0380740d97501603495129,
0x10dc2a8001ae1560b4da8540380901180a36c07c081b7000914e206f1320049101b0f818c2811707621c3b0860a6188002457321344c06911400c7591b054338dd89e0f60100c0bb09605c161b52ec014680000d2e642404c1040049101b1340ec4387610c14c31000732680268500d22280188412e6ec4f0aa04a6d4020500001a48c8490221a0428490804b00b08a006260bf8821122944c8080ae1a88a83f1921444401a07c0018fb99346c618d02473846c620dc3423100401d032688004ca0488991522c054324030591781e4870001ac899150d419c09c6200124406c700df1bc0007b2ef1760049101b0742585989e00813cba8e518a030071b91503041082636e3885f8150246d8bb000342804358491720049101b1361f45302b0a6188003990129182689615852862803030258a20c11c62fc0289a1a027800246490930032013401187b8b70ee14c3b0d20003d92299e338e60cd0b20fa0ac0a81236c0049101b0ec2d47f0531f83f4028d012a3fc0600e3725d80006b1ec118cf89f1520584c0ae10a0010080800c2780a13113e2786a0005562140a09f13c2b8548161580d4039b90061404b0851da04cdb98210203cdb00035c024f99760680cc1906d004650161b50001b9dd11a15a0506b08f26a62c002044102c85600915810cab1552a8000ae35515204447855300354be0d40008050220200c2b44b006142280000d61a83496689200c4f0860360ae1a8440581464505b000402359ccb9c7400acd18820006b84100a36c0702103d03e040db800380918df11a0de240001ae0127ccbb0aa0680cc1906d004650161b5000ee88d2000dc2140e90c00c020508a0094002650d204a88c17805076340358b315419c9800124420c178410180381a807372000d70093e65d81a0330641b4011940582dc250440a4214da89d13806c004ca0dc34cbf8253442300283b1a06c0a59032404849800124420c17841,
0x13280dc1786b0c2000d1b990d00f04c8300127ccbb00048a474178060102884080035c0a40382802609c0784608a244b61aa02a048db0560d43243002206c2204a02104c6dc5b095018038dc97236240c901210040bc201942ec184001a37321a08d11c06e000d701c0842381e866078234003bb2344703782f0006b8181f31322001b02d36a1e02108e07a1981e08d0ce1504106911400c4f07b0080605d84b0940a8630050a02986817606e0bc001a37321203080035c024f997607e210379bb05201cdc8280266dc1380f36c2a80006841cf211806e0a8194100c40704843002206c000d71331081bcdd82900e6e41401336e09c079b6004264bd90105446c7586911400c4f07b0080605d84b09401468176328208280a600068dcc84874e0bc328200266dc6215320201cdc8382420082a1940c00882013305e0b0da9a900a140530d02040d80b97600068dcc848488128538040d02143e08a0064b00b0180bc22c0b97618c1f41b80034612034047488bb8e23a605e1102502f001329118250c0000d701c04808c051b603e040db8ad000ee88e11a0800180413d0b624c2c99f1124643086e3721e4cc865230180081b70006b80e04207a0f0828d932a2d05f09020e418151760620885684000068c340477747107bafd4a422c0105432822c001a30d011ce22fd4a446c2001121410000006010ae5b1a0e14e0e84d9750fa4080b8cb1560d81b9730d22280189e0c60102797600068dcc9a114c1bc1f9bb0041506910520c41c150c600a2f45d8d03280b00b97636a001d3230090910e20f60fa29c600600206dc001ae0381081e83c0024880d87d14c24c480ad000ee87b0473786f8e011a1a42ec1d1750960144c0d0000e64d084848a32c001ae0607cc4c88005a6d43c09e00813c2108e07a1981e08d0ce1acbb0aa17218c0039944668518049156000d70093e65d81f8973761241a033064094da8023280011806a,
0x10ea1d039975018038bb02900e6e41401336e09c079b60001ac7b8081a4044a3988268044021840aa050019ec0445002c0c31706c8a799b2c802c068b10fc3081082632e1e4688c90720601001a07c0e09089108a120001ae012028f98351060300702900e6e41401336e09c079b63705d81d01e2e81003a8740e65d40006b1ee020bc0d106c10c0b1ea3a6490004a8010350128d12fc5f45782218e2dc0a8120420980201809820c0600e06a000d70093e60a4039b905004cdb82701e6d82206407a05c568310440f01b176094000d18400024880d83b13e1d85a8400b81340600e372110320051a01b01e84b17605c568310440f01b17600068c7b04a092008ca0dd0008883506e0881dc2985d09a030070fe2da268b70ed0006b8049f305201cdc82802609c079b600a3404a02104c6dc2603d02e2b4188220780d8bb000346e74358400082789d92e246018040220882845010b0c80f4001a30560f01885125e008ca0130400f0db8250be1901e9b500068c8d83616e0540902104c0100c0c706c0300704c16405c369761fe2240d0073722d4328fc168120079b6004040771b73280942f86407a6d4001a32368981e083200001263a01ee6841b0060b028c000d61a43516a82f0182545b11f0342f02c8421e0330dd01906e0201f897376440200600440d8001ae05e1ac308490680cc1902536a6e41e17600068dcc83d13c5781e98616243c0580d1602bc5d0920100740c9100c011c004ca4468bc152261a41081011e0422504417636e000d702f0d6184248340660c8129b5078000d1b9944e100c80d702800c678d60aa23c5890f2d2698a08060f2438000d645e350138d22fe0251303d14e0109708a0064b00b12314a0185207a0b4454000d64620ac1b8a21c60049101b1ca3140600e150304108261c42fc0a8122ec0180404608a2442400f36c158350c90c00881001336e068039b907c0e09080205a2001b1b5,
0x137203c000d273200c54803000d540c92c006001b1016114010002b8024058090002ba00c018120002cc0200402400003818016020678b015e2e84901501a024050470220380c00002e0025481203a0000b8001aa0340c817024034000260140dc0a80a0000ac0b8600000240002501a034000003020200400000035c0a82e000000148121e00480a00045c01c2881400132c0000035c01c0a82203e0700011a0280a80a176000948099040265d8002500202e0081760009280301700c5d8002440040d00100022e088198020004540f8320040008981c09203c0011902a338dd80f000f200a0cd37403c003c6026330dd00f000c70090ca37003c003c00200b0da80f000ee80302536a03c003100040080719400c0003400f154018070004600282200601c00111009012038f99760004740380035c5e4288070380901180a36c07c081b70001bc070303e61482001b0006b8978310380901180a36c07c081b70001be6500701c0e84b09e00805409175028080099b703401cdc83e0704845680a01e6d80b8cb17218cbb03909e078ba04010e218310260001ac0300e00c0501001336e068039b907c0e09085115a028079b602e088bb0000d6e60130012447c4f81ef08006c178080ae1a88a0c90c00007b22344c8a9164ca01c0049101b07627c2e85c09a030071b92ec0146806c176018260000d6e612282215a0b42f86d36a00035a22774050f701905c23027041016034390710e00049109d1381000d8000dc3da6502a1a60440580d1183241001a07c0e0908721221182400035c024051f306a20c0600e2ec0a4039b905004cdb82701e6d8388700720600886810a2cc0f1740801d43a0732ea00035b981ee018219e83ce02c06967340370e90143d67a4b105b056054091931b2120648200340f81c12100c0741b04706e7c80d83907e1bc150c80bc29c0208a0064b00b0180746ec001ae012028f9835106078ba040,
0x10bc00001004000000538180020480b00041c000640130000017e802136010000000120041d1750060100004c000078ba0400040040000034000c3a975008000cf8020e85d40200033a00439975008000cd8000024880d87f234040a3145186018028d00d800c0880e00005c258bb0040007b00423e0304a9000346787c8ac0081544796f1280848f02008401cdb976104260010ae0302140c86303c5d02008710c188058081602bc5d09202a0340484700005c05014]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_4 : ¬ FormulaSat F_4 :=
  checkW2_sound F_4 c_K_4 11 c_Sw_4 (by decide +kernel)

theorem f_3_eq : (fun x : Fin 3 → Bool => f_2 (insertBit ⟨3, by omega⟩ false x)) = f_3 := by
  funext x
  revert x
  decide +kernel
theorem f_4_eq : (fun x : Fin 3 → Bool => f_2 (insertBit ⟨3, by omega⟩ true x)) = f_4 := by
  funext x
  revert x
  decide +kernel
theorem f_2_eq : (fun x : Fin 4 → Bool => f_1 (insertBit ⟨3, by omega⟩ true x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem f_1_eq : (fun x : Fin 5 → Bool => f_0 (insertBit ⟨0, by omega⟩ true x)) = f_1 := by
  funext x
  revert x
  decide +kernel

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 3 f_3 t → 5 ≤ t :=
  LinkN.size_of_unsat2 3 4 f_3 (List.range (2 ^ 3)) (fun _ h => List.mem_range.1 h) unsat_3
theorem lower_4 : ∀ t : ℕ, HasCircuitSize 3 f_4 t → 5 ≤ t :=
  LinkN.size_of_unsat2 3 4 f_4 (List.range (2 ^ 3)) (fun _ h => List.mem_range.1 h) unsat_4
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 f_2 t → 7 ≤ t := by
  exact size_ge_add_two_of_restrict f_2 ⟨3, by omega⟩
    ⟨(fun k : Fin 3 => (3 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (1 : ℕ).testBit k.val), (fun k : Fin 3 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (1 : ℕ).testBit k.val), (fun k : Fin 3 => (0 : ℕ).testBit k.val), by decide⟩
    5
    (by rw [f_3_eq]; intro t ht; have := lower_3 t ht; omega)
    (by rw [f_4_eq]; intro t ht; have := lower_4 t ht; omega)
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 f_1 t → 8 ≤ t := by
  exact size_ge_add_one_of_restrict f_1 ⟨3, by omega⟩ true
    ⟨(fun k : Fin 4 => (6 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (1 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    7 (by rw [f_2_eq]; exact lower_2)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 f_0 t → 9 ≤ t := by
  exact size_ge_add_one_of_restrict f_0 ⟨0, by omega⟩ true
    ⟨(fun k : Fin 5 => (2 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (1 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    8 (by rw [f_1_eq]; exact lower_1)

end PEqualNP.Outside.V_meta_126436__k9.Helpers

theorem PEqualNP.Outside.V_meta_126436__k9 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11570733239179083795 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11570733239179083795 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126436__k9.Helpers.upperHalf, PEqualNP.Outside.V_meta_126436__k9.Helpers.lower_0⟩
