import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_126438__k9.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 6 → Bool) : Bool := (12153148396846753879 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 5 → Bool) : Bool := (2290321543 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 4 → Bool) : Bool := (33671 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 3 → Bool) : Bool := (135 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 3 → Bool) : Bool := (131 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [6, 10]⟩, ⟨.not, [12]⟩, ⟨.or, [11, 13]⟩], 14⟩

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
0x1000000000cce6000818ee5f2cafca8032993572015a00c919b22520064000000000238008de3c00000000000dd003731c000fab1560000001558d0046866005480000000000000a80000000000000000000029c00000000000000000000370063000000062c000000068018ac48000000c461c000053000000000000018600000ca00000000185c200000320c36ca2006d3654aa40046630000000000000000000000000000000000306000000000000045e2d82c080000000028db0d700602ff7e000000000be800000000002f800000000000001fdac006ab522b14005ee277abcde00177005d8017500002e800005cc007e3eb4e2511b9192e31087dc0016f515ba1c0000436db6cb5da800d22118cf90c001eed36800286ced10028216000027e156600140c56500424016400340000000070836300278006112a7538000000000000058800cf00000000000002c200004200000000000000300d9367a4d1e4000000582be133c2660e24279380000005793000000005400000000106670000000000a4009700258805f188442e160041400776697a08cc00000015d00572060000000015b00408015a0000001593b4052a940056196ca26976af5600000000000555920000000000000550010000322a675a9545fefe00130007439a4c000000002a00000000014f000000000493f4965c003f1f6302516c014e00535f54c003e4014b003e0014a48d26914700241eef600519ea00000000145001c9e8c7001c688c60050de7420000282c5001c1888f7908c3c0f020540a08008241a0a,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007cbe200000000000f8003dfee000000000007b40000000000000f64f7d600000000000473c5873c9dce80000611bd826e2d00001399c4de6c00004d51ac000231e08bf5167d2000000000000000018ef5faf97abc3680001e8f3f9801e5f2003c7e2007840000000000000001247e3e1e923c1dfef22bba00000000000000000000000d4b0891e7726933edccbb40000000001217bb88eed98f65d9d8174c1103b97803afd6eaf525c06e9f4ba200007439fcee680001cc0a00c40000072c1c0203800012de50039200000025800000000000e40038e00000038dc50000001c40000386000000384000000000000070400000000001c0df8000000df6f779bb1680000eb0000000341100001ba004ad0e000000001b90000176ba00000000014000005710a1800000006400000e82c8c000009c000000000000042ae44c00004a80000001b3702c0000074000000036102b00001b7db11653b5da00000000000170000000000000000000b7006cc0000756cb6328748036055d791001ae741af5bac3539c0000d58000000000024e00000000000006ab52b634801cce55a801c839158024c005a38d67250000000000000001a8000034e00d3000000000000000021a100124d2e924722711510600412c9c3a358c840000d1003420090001c0000000001a0000033f9e6f800d11f00001603833801bc00298023c0000000019d00673379a000000000,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a04fe7c000000000000000000000000000000000000000000001f4f98000000000000000000000000000000000000000000000000000]

noncomputable def c_K_3 : List Nat := unpack 9 c_Kw_3

def c_Sw_3 : List Nat := [
0x116252cd080c284008870d20f85bcb814103e47c5080045132913a084088090317f2c60109a08c17e0006b17a2f85e06a02b28414c7d0340008a2652062fe354a084631e038069082c646803801284504c700095000d028f30222000700d212594c98070023cc631920012a001a092f2000371b10720c00d1bb000ee9001c22325e00e8130ae2201d8053d00007b4a83846808c17e2ee074bd1792f05dc0018041ee10cd0223080f81e83c30605096953000688780f20983d0cd191044610ef9de3ba60c001a20986687b9530103ac7410035054c0024c48e1307a99003c30c230070020b8c38ab2c8184004a840c011001593140244519018a00003206008559ad8ad30e0784713000e004768ec0012a1001572c80384f0ae0c2590c88002b88210300528a01c009451e8668670c50ca470180980f221c0031162cc618d31c2325a03807f00e0047788a0122a40d80e01a588b3806000805032089500108e0f323801c0082e11459c048a908000100a08950018021592c4470630070023b476009152588002014112a0030042ae59c0707a2d059c0015c6c4618019b91821b86006d0b2000e21c23806f8de11c0de5780c15e37c02cfa1850009288e8f11e26e8770be17a2f05d9f43d260c001c630a738c180034a610e69830003ec969cc306000258eb046060df0033723ac168870da164001b10ac628df86b3083c4dd1d83ae4bc0292d30a694de0009da60c1482637a00cdc8eb3ce790f11f40b2694001b103861cdf06b3066f0004ed37e614128280066e4759e63c6784f01f4378000d881c30c6f84218537a002769bd34a720d28004e84ac959a50009cce09c734a001389c038a6940026f37e70cd28004da6f8e09a50009a8de9c034a001341bc37c69400266376748fa0003926e8e89f400047cdc9d03e8000369b13927d00040a34a7085612c00a6e8df92b37273ce21b1396718d29ca25a74cde9bc376002879f4,
0x15ee0f40a12d090170218190386f84a0931d20d82b1bf30a0007b06b09a0f0111841e80f81e83c08e60c000f909004865043032070241830066e4059f42d0080df8b9380218e08100720000c1be3620680b93b30a6ec2704d18e0007c9a31e8148c300d1380b0958091842ac2f17910e264139bf0066e4468952a41a0240223080f81e83c08e60c15823052098de82804a6f0001b10146f80d017276614dd8001f2c5c6380a0243282197a37c5c0280c716a1201118407c0f41e0473060c4c28f40003e52293b0de078038011de4b8670fa20e2b04f80e314514068791305904385e2d02e4e008638200cdc8780406fc2704d0146f80010e0a031c5a8480446101f03d07811cc183130a6c4ab8f12f40007ca452343d07a199140024ce007002044004a8418010ad8ac0104b80488a3305100020a00c010ab35f15a3e8020fa05e2c02505b2420006b22940c8ac129040080082582f1603282197a02e068390921640309d81f1666680992e136084019b90200580a80f3764102a8320664acc28480446101f03d07811cc18001f24708d0692ae1786c95e0566ec019b9180360368a40b228c003bb3884708d06f21c234af0d92be360520a3062000d884521c5c0638b531055cd70480446101f03d07811cc181c032614df0001f29152597a01e0fcdd8001826c4002223881a88d9700066e4468480446101f03d07811cc185e0566ec1186d148164518003620282281930a438df0001f2eed25a0123457c020020961cc390921640309d81f1666680992e136084019b92be040079bb09c134820550640cc958000306c40e01937c614240223080f81e83c08e60c000f94964698b10e1ca5940410e1d638c000f648a6707c3983343d0b781425a3f87e8001ec3e07a2ef2ca0509693626a0007b19c1f03d0cd04d21c3802d0040044cced00c104204870009948a06a02a2f6530020022644c4ec80099435015179296010a6049,
0x10003d97790f1903980a12d0904dc000f64926787804d21810c2e1dc3065bc240d30446105117e2fa0007b22948a928d039e2120740983427215c4403b001328048d51e8074b88341c243cd10880760b47a00a0246f8178b00012a058a082368a4128f80d809c4d1220f8370df9f42e00dc7680205a002540b141046c350251a43507a01425a4085b8a7254704ac8b614c2e8e00081d60e0b28483200d82b1bf0c84a46699e2940102485a3780f00b83907e0dc768021f6380319bb0000603b9be36208412124224198478c405a0783787f0e0200388ec256614004a80122c48d8f64503c80214828e518000d61a8b347681d02615c4403b1b8348028009502c51417e1d8010010053e27c0004a81625f8690d41b876c2982f03a04c999320013291417e1a6348020022724d06907c1181ec5f90b1a2030410810c60026500940281d042280485fc621632f236c6785109e038068c400447c508c62ee5f07980900c3b4000f6451328e122a73c88c8c227740e7512ca80102a448842284434508f31a41f0bc9722e665c8500c1062043198a152100002281ac8aa540040065fc121591883e06f9420045a8860dc18843cba1763365980608310218c57841154100470070021c4ca04601c278570c62ee358a280d1d80007b2289947091539e44646113ba044b2a0040051da01c008111e446cb716d1883708616b19420c0111022248c3e80e01a31c631773020007b2289947091522323089dd022595002002a091d801c008ed1d84c0004a801055c630c632a4240380105c118004a80100150495918e3e06e0c41be508060af0822a8470070020446381b0000a06b22344e8965400800a5fcbc17a04c5f0ad8ca29a46c791202840305784115430c000281ac88d138052fe5e0bd0262f8d50578c73525ec828642526f0c28002361ac239a362411cda1170c00c87512b30a0008d86b08e68d8f03e0284b4240941260007b0f4,
0x117e01017853118238060820ce104380060361bc008111a20dc7680200a0025415b4468a06a17f1420246880615c2783e9112344205090d0012a0ad97f2f6238a890f0008017788a018230410b10927bc0e8133dc7b4020021a4014f600095056c57a281a85f84401d02615c4403b001328bf0d51007940c10637c7d0bc000400819dd1190fe00cdc8350f0080df84e09a028df0004564708c06b0f82a03000337230036859232614af09d0584ac001bc37c7088c06f38094c38809154630000066a8021552010e001c6188e0002c8582ab0de1f07a0be1e26004007122a3f40f06f12c0acdd88d0be09cdf89d0584ac2c0051dc7d0019b918408c0c1be052098de82804a6f07907f0e0198478f800e0047790a13e228680a00900025415b012344040eb1681d02a07520a00100a081a8460e124b488131269a39506811587c0b81a41e8540103ac7207e23c030a10020f6188858d103e0e89107c2ee002542014103508c1c24969102624d346681158f620a050968480e82d02e84412824cd80081d66bc0020148813126a527403f4019b91360849581002c054079bb0006c46200b3e86140020741c468370f20066e44c0780406fc2704d0146f800207234470358c436c45c660321d44acc28081d60f8b80371da008360180ee6f8fa0242484483308f188078378ec1e4200388f405a3243f8702a64e8449831fa0025400916246c7c0081d61a8d60a2032114000dc0743e0d880a0246f8c28009502c5040d4236bd4261a34523c8020020e63883002c2563e4d015d04c6f47b99f20a094de00c1e007c004ca1a846c1206f1b83706881e0de4784a82b3761cc710600584ac060f00006c4051be1fc1fc3801203e3e0400711e43d0168009500245891b1ec3f4658550640cc9590c14a210de97f0103ac738fd032114df03821e05c0d1bb30a001038f6452c5c348fe1ac424002071ec8a522a4a73c3f40a12d0905407f0fd,
0x10123440305109e130d68d7024114019b90167d00801602a03cdd8003620700c8b730a6f8004a82b668c24a231ee1b88c08c0e40a8a60040044f05388c1a401c008ec1102000280095056d11a284625f84b8f9240530020022782005388c1a458c1d0971706f4019b91e20400b01501e6ec001b11742985b15a1f43405009f30a700bc8f31b633c048060ca260008111a22a46486a14439c004a82b668c24a231ee1b88c24a16e7a8020020764c40280095056c5697e1a45e4460041182fc0601f0ce1880e81306e3b4010800013291197e1a45e8bc0a7110200b180512e2e0de80337202cfa01002c054079bb0006c4950a716e570971853825e47998d28001c048ac0ca260008111a20025415b0923dc3711840c8a0560a900e50c628001642c1580981522881d0e703230c538b72b625c5c11506a2141b0e82006fc019b90167d00801602a6a8aa0a51086f44c0300e00180d86f002044079bb0006c45d0a616c404c29c01de1102e8f21a20025415b3466f0df1c0384125119a01ec328048aa0762382b8670822402884f2820e85081208a00cdc80b3e80400b0152ee0c0380060361bc008111a203cdd8001de1106581425a120651b1038064350ae30a6f8004a82b668cde1be38070824a233403d87a0f20e21b8001bc37c700e12530de3bc3707108840c618a716e408c280095056cde1be38070824a233403d9e08f31940245503b11c15c338411201442794100a284090450066e4059f430a0400b0152ee0c0380060361bc008111a203cdd800362070df00095056ce12233403d9e0bc70dc30c0a12d090558aa8001ec3d17a0ae0066e4059f430a25c6501f0040144c0d11706f40801602a03cdd8003620025415b4465e0bd17c2fe098029180dc1a85500337202cfa18519a6dcde01002c054079bb0006c4001184481a8370980001b8d880a1306f807830376001001c240e4644f00915c2783e9101b633cb6169,
0x107c2701612b046060df02904c6f4140253780026520f3441bc2c80337202cfa18507e1fc1d81002c0541c800362068dd800400ee91106e0ae00cdc84e09a0008e1182344598b0510103ac728e3000bb82639848a088111841a834c8a113000800d139907400cdc80b3e80fc3f83b0200580a8390002388c07a03e6680988c1bc3b4368020a20e8380060361bc008111a2164d881a02e15cc29bb0012a0ad84c34613c278f10be09cdf89d0066e41f09c0584ac1181837c0a4131bd050094de00099483c263a70de238060e216400014385054b6d1807a23a1b8008110123446e8520f40025415b41c230038f61ea000590b05701b8020730e4248000d61a8b68368341bc24040000994801110d50a2050968480ec17494094126150040eb36a0002620f496935293a709e0100104b1640bc580770306f82505b242268139bf0183c00f8b333404c3002c2560026520f0de46c1f03f072310059f430a000d881a376001dd22240e1b81d8520f412c15034012144279410742844b8120146f81203e0066e4059f40601c00301b0de004088d10200580a8390000ec040eb1c81f8d881a02e15cc29bb0012a0ad84c34688c2c8091a20182907a1380b09585109e418019b90b23046d0230306f81482637a0a0129bc0012a0ad9a377488c2386f0763847d8341000ec6b9ab3046c8b01b83802cccd013074460940760a41e8048d100c1442784c07a170348f10a817c139bf1de2ec5e0bd17c7d0004a82b668d118470de4742c80429c6982485a1c20300f8371da008004ca4468a5168261a80ec019b912c254159bb0dc30036859076328518a41b0364189851aa350728081d60e04507000c06c37801022344004a82b6130d1a450ae4b8670863823e8838b9380000d880f0606ec3289813c1c00301b0de0040888c1a02804f8d10012a0ad9a3384125118f70dc0ec5503b11c15c1d0670822403801b0de004088a112e0901092b,
0x1118590004a8400838218330641543b1852560001f1b10013282691b1ee1a90781b18e0240f06f0020b85597901c0343f9640012a1002090221306b0d70240289c043032070df03c2e019c2807e09a160188681141c00301b0de004088d130a24c004a82b61fc2184c1880f00c81c37c1381886811413cc2800400134e211a0ce02c469f430a0002691d09e00cdc8300200580a80f376000871b1000801dd9c40d44688e04e0284b4241381a84dc699362284d489800400135cc84d0066e4059f40483a83c89108413c1504b0682003c02037e1382680a37c0002c9b10660c82a8761180509693f27c4f4240050ce24cc292b0012a0ad9a20b00107e1a40921685880c0fe0d41016110c704a6012014130218190386f83a8e906c158df83c2e01602804103e3b43d14b0541b40109033404c2c8051180c43408a0e00180d86f0020446898509024c004a82b66886a067008008028fc3461f42485a1c018c338091a2018bc80095056c6a1784508a91717a40e8241287f29e69cba804004348f581d026014038011d8220004a82b6350bc22845c5e8028252fc19c0606715e000142cc054dd91184103a1043107b000601001786ee1e8001b1014048df0210481603f85305e0102505b08413c3d1250da0082412b001329c29a20dc351180900006c40e18937c0cc5412b0001b91822938a1fc001b10ac62cdf8331501601d048256002651a20dc8c11584f0006c41003537e0841212b0001b91822b2360e8020d2142048051be09416c210350406fc00059362068dd8581b4378768170442281d07000c06c37801022344c28480f4494cd0131181b40109000a13c3f80095056c2609311c4f49f13f0900026504c344354480893066440a12d090000261a21e03c87a08e05412c1a0a112e048051be0006c40d1bb0b03682b85900a2300b8221140e8380060361bc008111a2614278480012a0ad84c4621fc019b91dc7d02c048,
0x11aa05c1d83005406c0100509654c1e0893063242386113001c230310ea1343b0430e00182006f0020b80700d0fe318c28009503dc0404e0100f07584413a0b0958540be00cdc83e00a264139bf046060df02904c6f414025378002542085ec83d7e86f0623102386113001c230520167d0c28003620681883c0e00182006f0020b80700d0fe318dd80095068c042fd5ea8c03704b042090270a8232110059f4256000d881c0321a8040eb0702280b98537c000262005fabd51806e7760c40204b0e61c8490001ac83d6d01b1c81f81d8470c2260038460626140403c1d606c2680007c0b42187000c1003780105c0380687f18c6c40d1bb0012a0d1808236ee8291870ca000031566b6ac456a0608e0100109105e14c0900a37c128210350406fc7b8df19a11c1805702e0e045185001328d1a0840046c3706b08e06c1a080036001004ca4460a81804103e3b40107a02652c004ca40088c150d4036148c301b00a5882680601c0343f8c62740242a84f0b20c0004a809a0f04a8500621a0879851820acdd8003620f00004d0d046c7b00918e0240317901c0343f8c60012a10480809a0001585e3766c41007909a144df8002388043411a0aa050968480e82d40b81a3761742a8320664ac640e614a210de8ff24c190359bc30a00026a010d2164b400a37c2645c9c010c7040002b0bc6ecd88510004710091a4101a02680337208c0c1be052098de82804a6f0001b109a0008e11a0d0460288780406fc2880a37c0008e11a2301ac26987156514620000b21f8280310d0228c286709a6c40785809e06c028110866ec3080708c0783780105c0380687f2c80025404d4000c0019b90600400b0150004710011a6221600a12d0901742a8320664ac640e614a210de8ff24c190359bc0000f8d883c0b0614004ca09a8210791b0360d8748750ac6fc0d98500132826a0841e46c7b858012078378dd0a4474c306e0020b80700d,
0x10146f8001b10420901501b00410c1800405a0bc361f42560025406e236030a280d2383f8190ed2960a8368020380b4120212560d442836320190359bc15c1a80c8450100f07583821e0ac0b81a376614df8003620280903337c0bc361f40012a03711b402010471f23e6458938081d60e08782b02e068dd8480081242d0b10180a83683a1040dc768023200d8428640d66f0001b10400d41881c05a0bc361f437e6141e0009501b88da014500cc1a19d292200004ca4468046a81c0c6514068320382040603703a04c310411063b4a614b03c0080280095088d00a284543501883821e05c1c83f3766140403c1d60b0159700012a08d9c44440bc0700d0fe588b38321da52c0f00200a018004a84028a1150041a888c0e10116c2985d1c015c1a80c81c37c614000f60d61241600405e14c2505b0840006b2284543501581e0a60bc020021e80142505b084118a983c11260c660120146f8001b10420901892b044078378660dc0044587f09c02cfa18506611c004a81ee0ac820020ee268139bf1b83d0028033720b01e07403c1bc260ad1300044587f0566ec6104e046060df02904c6f414025378002540f70de11c040eb168258348f100013177af4620474160080783ac5a07403c1bc4b02b3761a4260ad1300044587f1e200cdc8600584ac610230306f81482637a0a0129bc0660a8368021e8014270009503dd188310720c4ac03f3765c0190ed004470328ad13052c7a00508c54c1e0893063303602203c1bc3306e00222c3f84e0167d0c28009503dc1506e0661f49180c06e074098620f610441800994b310482a2f08a9118320103ac9391606c214d98320664ac001b10400d4df985000130d1afc0dc46d158460066e44d8212560400b01501e6ec2a8004028388e11a04400cdc80b3e85c0280790ea43c110850200580a80f376000d885606c3a0040eb1c63540b98537e000261a341cbdc373bb4440c41108a,
0x103a00803803002000000000c40100017d0061ec020002f600420810026004018006ec010a580600a004001790000a80a8000000ac0082400202c002300000fc0000b000888018212560580031e00203cdd816000c4000032026044a580603c0500900a37c0143e00301a0ec0b8380080200480b1d60b0060003626140080e0001a00b06d028014002da02a3b40a005000b340981300c000c0802004018000d702807c030000520401f00602802c0006f01c0b405800996018030030004680585c0d23c41e80c0a817c139bf01013c758440301c45d8bc01c0340598517a7d00011d00600cdc81002c054079bb0a20340011a2380180300c000bf00c10f018001778041ba0100020e02865802000410044560040008180092f002000e180e10e0040011901a758008001ee030ea8010005fc039d40020006a8052580040000600800cdc80c07c01421899022034139bf046060df02904c6f41402537801c004a8002410010770306f85689800222c3f89a04e6fc6e0f400a0880c80401801c004a84020342e0691e20f42a05f04e6fc0404f1d61100302b1de2ec5e0bd17c7d0038009504740601425a1202e9031960007b2fc00c1c0030400de0041700e01a1fc63000950804040040e00182006f0020b80700d0fe3180c8220167d0c280c0080025406e00e01c0088f1ec3d43300095083c04819314514088c40006c4078580167d0c280c3760380687f2c80025406e4000100901e1220442103a]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW2_sound F_3 c_K_3 11 c_Sw_3 (by decide +kernel)
def F_4 : List (List Nat) := LinkN.enc2 3 4 (LinkN.rowFun 3 f_4) (List.range (2 ^ 3))

def c_Kw_4 : List Nat := [
0x1000000158ab800000018002ac0000002aa9d6a002a8000054ea40000544d800a8001a6004e0000000000000000000000000a780136000000000d200000480000000000000000001c000000000000000000001ac0000000000000000000052000000000005380000000ec000000000000000534005100000000000002980000000000000000014ba5000014907002914700000014600268d400002653097001a68b44000028600000000000000000142000028200005027f3e004f67800000000000000027600004e80000000000000000000000003452c00004e40000004e000d067b3801379b3366a00000000000000000000000000000004d2660000000013200000000000000000000000013198140746897cba5b2c004ac0000004a80000000019929000025000002540127000000000002524c000013c00cb1793994000000000009288e486700000000000002469300248000000000000026931929100488440000000cc4b642400000004840000478e58e659006c951f00478000000000000000084008e003181200323145cc40047400496198d851c0000000c18da34c51a0000001198c45e2c0000000008c45c5514c00000001143080226bf00002251144afa210f00000000000000010e0043618605e8b4584809a21785f43a1800008591c7000000000000002ec0000852e90a84000000109000dc01088397906000000000000000000b9831748c3682a086a5c002e08a000041000b70000103030000204803f96cb50100000000000400b2b65a8a0221a0201c060d008080a15,
0x10000000000000001cbe57240000e471c0000e30000000000000000000000000000000000000000000000000000000000000000000000000000000e280000000000000000000000000000001c40000000000000000000000000000000088343f70cfafe0000161c200705fa00e000000000000001bfdf6f40000de3f377ba000000000000000000060cf73b8dbed80000006d76800006cf6400d8ec001af0000000000000000fbd72bd5cad7d3e5f0f7d6eb357aad4bd800000000001a8d3e9b4af57a3cf49a33e000000000689e4f13d95de1a156680219f21bbddced2167b3b9c76083379acc8000198cbe5b2a00006500c0b0400000eb0c83c5793559eb2400c88000000750000000000032000c78000000c76340000006300000c5800018a000000000006240000000000188c38000000c361709830c00000e900000003215001d182001044e79000000181000015456c000000000900000401300000000015400002a095ce00000002e00000fc2c00000003e00000000000003980031000007c0000000280a1e800000072aa5c87871801c400001dcece1bf800017e00002fae000002f800bdde801793a801be74005e00000bb9cc0176540014e0000001bc006ea9800000000001750000000dcba0014b73525c9461e14dc5b600391c4e000005c2dea2005b8dedab68000000b600000d900000016b6c0000000b50000169b459ecc000014ecb640058d420000001af620035800000000000000000000a06a802c20000002c01d1e57d3e0037578db5d00570015b000013d5a00002b200,
0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000168b32c0000000000000000e70000000000000000000000000003fd6400000000000000039bcc0000000000000000000000000b1]

noncomputable def c_K_4 : List Nat := unpack 9 c_Kw_4

def c_Sw_4 : List Nat := [
0x1226260019790c606816809304000b58153084780011c4001b88d31512e00cbc8ca09a05c7481a02c6101081130c0800f1830008c48e20f0de258010841065a0000d61a489d158d404a1cc008431562a02406c0681380b8e90e62284e0801c6130089860167387e0006c62bc8e803112018728ec12c2604b92c17a2243984c022618870a511c058c200108602ce70fc1562fc0011d1ec38c030e51d810c4b09812e4b0310c11501380b8e921a5d08e81e30602ce70fc0004747b04917e0409b8cf19c3340018041ee105a00c01c40cac1172f6488c01873763ec0a02a1362500c9261144ac300a70ca150c286d1f40605a048110294030e51d84f49c8dc11c058c213e1bc1887188917e1cc2601130c004218ab1c81380b8e90167387e00023ae9c960592a0030070f11f60501515419600254205412010ab15924c34c3f80c01c3c02b01405426c93000950815038042ae4ac0c92d2584ac0015c6c43e8138eb1f46b4a4800098668cf19c1f23b07d14904e3ac760061ca1040004c1e03d0cd19e1e4672548b400c3947684103e1887188917e1cc2601130c004218ab1c82d0270171d202ce70fc0004766594504e3ac770ec03e2604b89600132dd30b4168604191b836e6d8da9ce374524001c61f8658a480034a3acca9490003ec72994292000258ab034058c20032f22ac078423803f00016b07e534c30e52942d0c09a033e6780f8eb28a54cc18009da5241081130c00cbc8ab3686c8d81ce1f854c0016b07c52cc20e529260c004ed37e5140f0200065e4559b33626bcd71ce306000b585329861409945304002769bd2a6640a98004e83a4749530009ccc418f2a60013898731a54c0026f30c62ca98004da614c49530009acc21882a60013418330c54c00266304668e7000392604cc9ce00047cbc99839c0003696b3227380040a2a6628a987903e608c38e930265cc6179326638b58ea1d666cc2984306002879ce,
0x1222128120602ee0e829985018400a789403232c941551102982803e21812c1282204c4687081b080620428ed01407c1c02e1d008c1e0480da3e80c0140542705e80e22a1043e08a2f41441f98600c394609170c4438748032f202ce70fc1b62fc248153082600004d0dc1ac8c81000a69cd31a53480026502a1aa2140100a03e214004a845081c5782a1a43406a1111b24d8080051e83cc79046008284b48b90013291522e41a0a86990c2c84cce18042ca1481b0009508a1038af05435067885004178428001ac3406a2da1e20084385e10c214140001ac89907a310563b40812f09e0e433800300801bb8b61e01084782430a2442a9870cc098c40002d62d83e0061ca3048b86221c0002686e23236c6d85f0c6024068133043f00004d1ee464348b60040284385e10c2143780438401c388b400a3b4648290065e4059ce0104306d80d0262fc168093042608e03c0460c4748002d62d87e00009a1b87c8c117a0382d06b0c80bc4802530c3c02108f0486144885530e198131880065e4059ce0704445305007c3f05f84902a6104c00009a1b87c86b16c0649495616c49ca887f1de030071151f6050ad0c103000254206414830040f0032060d08f11e0002540081624545e8810760bc0020816483c04902018038c90b70882745b1570008290615c00a30406080204000590b05662f40016b1521a8be91530e0c41183c1823f07480009a1b8798620005ac1f05014c2f4c20310460f0310fc1d20002686e1ea45c0016b08006c709193100c41183c2363f07480009a1b87890e1d86fc560ae15a524dc800994468d11c421a010b015f0000a16602a6ec88c8282509635cc30000665ac002d40d046c15903254564220190301e82b0000112a001a0c15e3ec011050b81141a8001ac801668970065e4320bf09225c4c0002388150006e2343900016b04a484c30091886080006e22e2fc0016b048480c28091866080006e,
0x10bc1b03983a0a6614118e80a20fcc30002d60a41702820a01c4b81216c01404086100390059ce1d23f0004ca5b683502a000dc26c3b86916410c0083c156374878009948c06aa484a63cc4a0770d22cc218010782ac3a114001329180d549894c7a88a0ee1a42b8430020f05587217c002652301aa929298f1112018728431780b015847000801778801d80f0560ae15a524000f90863b01e0ac15c2b4a48061ca2f01602b08e21842083014270400fb1a21602181f11226c4a01925c5703d03b0681585507e0b2001078af00621c138eb12a314019790167383302617e1240a984130290a193f2f01441f9862841d80d840310504be06a15261c0083c1560740683d0005ac049821f80010686e620bb84307310c1b08280712e0485b00501000cbc8631880b461800994b6d0411c41a8003731110821c3100041e3596d08300442442083000359040d25aa2180083c1561d40d8403100740683d0005ac049821f8000372ee5f6c403e02905c0a07490300046d6a2db0561cc788860003586a2da0c400842083000358690d45aa1780016b02a0e05005d3080a4170280bc18874800994835663760dc46c6986c21812c12986044098c40002d60240410500e608004ca41ab31bb06e23634c150620ba3543980a18c3204280406600cbc91f034058c20210226181001e30601c388b400a2580020f9944710206f0861746a873014318640850080cc6d071168014078032f21340b8e9034058c20210226181001e3062582186d0c42280004d0781b07d0180f20504f15d0680f00000841c1b4030e52160b0158472e6520a38c5060608578032f238c3e07d034058c20210226181001e3062287e00009a0243106c0b6030071150281b47d0180f22780020e15c0201e00c01c4541a05b0d80503e02a0da3e80c0410900f0118311d2000b59191f8018728c122e1888700009a1b84501000a4c4b08cc1b20dc020071ac208d19a2,
0x100e070378080ac1ec3985e0040482b8b116003c030e50860d0d59a9078524002db3441b88d99d0ba018728433546a07a83c2920007b19b0b20041e0ab0e44481d0e603a034099820005ac1204a0a40d8011cc020014278390ce414020730bc01c0e06f0242c87f00f0101f01586100c394218340ba164c28fc000b6cd106e2366843880208a0d4000d61a83496686f0041141a81c0081cc2f0120d80203e02c1182cc2180701e1c4002db3441b88d9a11ea1740016b02a0e05005d3080a41702800801c0781c0b83a4002db0dc46d118261a61b00800539a3d0140701e63c80101216610c0786f0d80016d9a20dc46cd08f504e1c40083c1561d44601b0f0088370373100741600d0266080016b02a0e06b0823083f00006e2363d4138d10de0041e0ab1be4583517f1243605d18703a0b006813304000b58240941481b1851f80003711b1ea09c6786c020014e500403813c1c90500e0d4040560f61cc2f00202415c588b008603c002db3441b88d9a11e21640083c1561c85f03a0a66140e84701a0f40016b0126087e0000dc3c5880560083683886f000b6dc282a460130138eb1f20f07c0f71ec524001a21ee0d0020330065e4268171d20680b184042044c302003c60c038700de2d0028960647382606c13620c0501f13a1106909a1260640c07a0ac1600a03b0680a85507e0b221c0020f15e1dc868af001328379a2388130b90d01a825c4683030400cbc833034058c20210226181001e3060041e0ab0d25488084d02e3a4020070e01bc5a00509826c4180a1dc274220d213424c0c8180f41582c0140760d0150aa0fc1644380041e2bcd186c2582584c80041e1bcd1a310980088388814a38c5c96a280378260822c44e86e08e06c59c9d9750ca150c28032f20cc0d01630808408986040078c18001ac81c3791834611c158690ee1a4138eb1f23e07b8f62920041e0ab0e822c420061ca10c450940a00f8c2089,
0x10c23800e80d0260041e0ab0ec1a02b06201403cce0300361e01100e33a00cbc8e30821080882d012608161880403f00020f9520483d8101984d0b680210a1181b86e0080a0170291d20cc4180a168014750a1010058168093040800a00041e5f91700e0180384085b0760483b80041e806540180180384085b0760483b8420c6024c102000083c8c81403206049925134050150d116a3bc0600e22a000574a84020200901709a3a40016b0b20580f01200083c34020136428b71061400e00a98417027c42848096094c30920aa61c110263100cc4180a168014078470005ac1000041e1a08d8120bc1b06b80414206809000236b6c3722a4588b9118241a81204289f0040482e04506a070004ca5b6e15118250660cc3903a0a66143a05107e6186f86a15261c3a81b0806200083c1562882e82b04e2542b08301403c1000d07a020c10fc00083c8d86b44411c8108b01c3c0209132303000020f5e8bd97c2fa1ee0cc378120d80700011b5b61b86a02604a88c1080208c0dc370ba1b00006b22a4588b86a0270341304180a1680140783312c0680020f2361bc100af06402ce70fc00046c8e81a0c01a4260830142d002899258434a283214e1942a1850020f0558a80901380b8e90167387e0e30065e40882c00083c8a1182340580b01a3082fc001170220000882130c5ac0a8493080003411503c078101831300008982c00c3942182c08e0007b0f25de1747808f0486144885530e198131882042401298601c1080020f2321ac2c8010782ac520a2000bb9cc24504e004558a427007406813304000b58240941481b0023960400284f07219c828040e61780381c0de048590fe01e0203e02b0c2018728433580f0a48271d61c42e8590681e8c28fc000b6cd106e2361580800539271c0201c04e3ac3885d1ea0f0a483920a01c378080ac1ec3985e0040482b8b116010c078005b66883711b1e21e808005390718e2804,
0x108a0d40022359a02c360620100f4000062d6178038fd02440c099820140100c000774098120031ce00cc40000de0189180c0140018e8030c81ac2d0bd02c0bc0f8153080003e8122d600cbc8060220780b82c0004680517e2880301a1241ce620059ce1f80041e0ab14617c0c8e30360008d11d00c008038bb01c6f8279bd0726f033930032080020180e0028140060008bc060140be064300c01c61a08680f0647380d81f05e2f40816326434c3f80c02c2dc2215b26a5b0090200140a00022f04a0180005418e614b58260446200300045e8a08d81002005c002092384680f83011a608059ce1f80012291d03600cbc86514e31c2a1853825180c8002d61000d8e00020f0558a33100440f01301a3f0c102c0008a177af45f6e952201410a03cb806200e001182da0140284683030402c7e05f03238c680d40de4340783239c040178bd02c7100a00206e0480b8730bc01c2316f1760382601f0500011797e5b60800083c15628cb8800488bbdcc80a0c81ac2d0bd02c0bc080153080003e8122d600cbc8200220780b80a05800117a31050434078992580c8e70004624688e8200065e40583039c3f06480e0523a40882d012608160002341a40b8251206180007d0065e40881e058048b58002348248e0680200000b8ca1d25ac130223100180022f46246c0501001433c670cd0005f9c201f0020f0558760d00d00d878044620710c201c07c118311d23f00022f2361a40306200e15c078061ca10c460610ea158340760361e0111880020f05581d00a034098fc060024c100045e46c348f603e174158001ecbbc0294e00a048002000320300b0ff0b02d4002ab00a014078003020280500f00035c0380701e0001481803e050004cb01e41007800166058af00e0240015c00f0f203c004a90281b4070000100484f00e00001c078281060b8148e920a01c4b80a16c0140f8180240200b02d0126081001400083c0705d,
0x47e8000240040000010a03c00000054004058560420283100700c0100101801a0006a00017a0582d06b2203742803e3080bc458740a20fcc300000c5ac048080146087e0010782ac5100504e2540181200068d1100b2105980585600c1783980a0c401c000d40560081b052016158310060140080384606e1b8060001a809c06805184038710230623a40e8030020f0559762780e87300000c5ac1204a0146147e0003468a40580d0203f00024400600c0d007096094c30920aa61c060b80320700580807a0000316b026608050007740404280f13e0080385c]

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
theorem f_2_eq : (fun x : Fin 4 → Bool => f_1 (insertBit ⟨2, by omega⟩ false x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem f_1_eq : (fun x : Fin 5 → Bool => f_0 (insertBit ⟨2, by omega⟩ false x)) = f_1 := by
  funext x
  revert x
  decide +kernel

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 3 f_3 t → 5 ≤ t :=
  LinkN.size_of_unsat2 3 4 f_3 (List.range (2 ^ 3)) (fun _ h => List.mem_range.1 h) unsat_3
theorem lower_4 : ∀ t : ℕ, HasCircuitSize 3 f_4 t → 5 ≤ t :=
  LinkN.size_of_unsat2 3 4 f_4 (List.range (2 ^ 3)) (fun _ h => List.mem_range.1 h) unsat_4
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 f_2 t → 7 ≤ t := by
  exact size_ge_add_two_of_restrict f_2 ⟨3, by omega⟩
    ⟨(fun k : Fin 3 => (2 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (3 : ℕ).testBit k.val), (fun k : Fin 3 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (2 : ℕ).testBit k.val), (fun k : Fin 3 => (0 : ℕ).testBit k.val), by decide⟩
    5
    (by rw [f_3_eq]; intro t ht; have := lower_3 t ht; omega)
    (by rw [f_4_eq]; intro t ht; have := lower_4 t ht; omega)
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 f_1 t → 8 ≤ t := by
  exact size_ge_add_one_of_restrict f_1 ⟨2, by omega⟩ false
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (3 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    7 (by rw [f_2_eq]; exact lower_2)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 f_0 t → 9 ≤ t := by
  exact size_ge_add_one_of_restrict f_0 ⟨2, by omega⟩ false
    ⟨(fun k : Fin 5 => (1 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (3 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    8 (by rw [f_1_eq]; exact lower_1)

end PEqualNP.Outside.V_meta_126438__k9.Helpers

theorem PEqualNP.Outside.V_meta_126438__k9 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12153148396846753879 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12153148396846753879 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126438__k9.Helpers.upperHalf, PEqualNP.Outside.V_meta_126438__k9.Helpers.lower_0⟩
