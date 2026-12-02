import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_126372__k9.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 6 → Bool) : Bool := (18403114820949573484 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 5 → Bool) : Bool := (1684827244 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 4 → Bool) : Bool := (25708 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 3 → Bool) : Bool := (108 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 3 → Bool) : Bool := (100 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [0, 9]⟩, ⟨.and, [1, 10]⟩, ⟨.not, [11]⟩, ⟨.and, [7, 12]⟩, ⟨.or, [3, 13]⟩], 14⟩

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
0x10000000ceb0002be00af5740000000000000ae00000000056eb40000242b200000019a000056000000000001570000000003455aaa0000002a9530004aa5510000001506653c00002500000000000000000053816000000000006580000ca00000000000000000000000ce0000000000000000008f038029a003323a988d0032400000000000000052c001f00000000000000000000196948c00322920000002900000000000000000c800a3d1a8a000000001440000000000000000000000000000022c75434518cc46100508000000000000000506813f004fa7a009e4ec0089444e80139004e000000031d8d376280000000000000000031000009b00000c3614d66933000000132988000130000000000004be5d2d003040000004b0012b000000000000025400000000000000000000004a65127000024c180007a4a006000000bf0000000009200000000021c01230b80092005f0000000000000000002f400000021801220000178000000001210048022bb1cae800b90000000388fc780000002e00000428de3ab75b120c0470000238364217c8c830046c00828d0000000002d400355a114bcb3000000000002c80000002c400b00000000440010c003457908665d0000233180045d5d1600454b9142d968b25856c4c011288c40010f0043a1a000000000415615c0000000000000000000000000c8010c002ac56810000000803fc2c00008500154a900426110700001510682c114f030000204008080200a60029480ff0000000fe003f5f8fb3f02836310780c0c30008080824,
0x1003e40000000000000dc6ddf0f7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d800000000000000000000000000000002b2936af67abd00000da28de67d3e00144a1792813e00006cd3db2000000000d8ec00000000000000000005e9dd7ebb5bac0000001abd500000f1d480351a700698000000000000000054547b3d270aa793c1df4af077e91dda300000000000150ec753a68b43a0cfe79da0000000019d76671d6ea003a536e802b9c3423003987e73cde69343ecce632e000065b2b94c980001920a0242000006443a082980000e5c83931e0000000000000638000000000018d00000018cc5800018a000031200000000188c38000000c30030a00c2003078200000018100602fe00110385c000038c0000000000000295f8e400000f400000004c2c000000000e2708000000388000000000000070701bc000028800000006034017d00001be29be00000000e000002810dec000000266f400280b47800bcb78000000001ba00bc5dc4e0000002ec98000ecdc00000000000badd00000278000000003700000000812e00005ccdb7216138006c0000000dbb880000001300001706d001b26bb780000006c0649a00005b80000005b400d700000d4006b5b00096b5daad20000000000000000000000002d0000025528000024c0000b380099660035400926a000016500591a60069000016300000009168801a00000094d20000002c4000000000cf000009761,
0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001be000000000000000000000000000000000000000000000deef376000000000000000000000000000000000000000000001ba7d0000000000000000dc8000000000000000000000000]

noncomputable def c_K_3 : List Nat := unpack 9 c_Kw_3

def c_Sw_3 : List Nat := [
0x141680d24a4f4a2949230f7210014550ab2d02006a0001ac8b5138d404a41c0d13b0a642c3a8740e60880002841ee15288f708e68d180d52080743410e0384640381901a620001790180e0ab9830001b88caae00640caa10200e08c291530012a0043544023f01812824e000ae1566aa3ec100b60ce408821820005e40a8480946180006e232ad4048fa05e3f07d8fa0002c95590205e40c810001642b95a10605e420839060002c95c1190604b89692c000571b110e2da4388c97628e5dc0002b1aa3dcd18474a242c0280804442c49039056018059831cc6c89a09d1883182401530c6c4990c20005fc159a308e8148c86929e000bc8e0178614060b93060003711729c000bc80d17e6200a8bd30c00037115274000bc82816e604060b8306000371132720689d08810e4e40018041ee10a500113225c2206a0b20012284c49c3d4a28011321b01906a0b00012284c4903cc9e80113236c2186a0ae0012284c4943c49e1af07a394148cb01238c001c4234670cf19a3443a00109a1361d8770ed34432c0004c336360008992ea5146c13d0009142624e33e39c008992e41846c13c0009142624833a1f43e9801386b8d69ac3566f8d80cb00071873194196000d28e332632c000fb134648658000962642381b304038bf09a0080643e07b0005e4108e331002c4687d3003a0738e607a264a514e306002768cb0be06cc100e2fc268d50f034e6f83d94e0005e4108cb310048651860013b4df94a0361180717e1346a4d41a634a6f8c10002f2378a5181016230c18009da6f4a70e60fa600740e729e32ca703d13200276bc81c638cae0004ea620c695c0009c8c398c2b8001381863145700026f30a620ae0004d8610c315c0009a8c19842b80013498130257000267304660df000392600cb9be00047cbf19637c0003697931e6f80040a2b8624ae0e407a600c38e32fc654c717932260c69990132664c298b304002879be,
0x1010478be18113e03c5191c03660890870308002650d42361bc3f0050fe1f8000d61a8339678b6006250188901500001402a4468a06789f00a020cf99d1d8002650d40545e44f10600e3fc4f0fa36808c2901913e0000211915a5785306b14840c2401530c0000d8b52a4408c117901a0743410e038464038193100008c80313e0805b067204400c10002f237c5d95b308000371195620244f0050801a41509236a53c018d720e0203183a0700308200f29404c110490a261c3203b002264160350c001805983014048c301105a000bc80d03a620730190001b88c8af0983e0d1a2741e2080109a0bc1144102c0022648b8000983e124a4f4a43d8300021340506585e08a2081600113e18031039250568529160700303306f3082648b90807a3340300b30602809186092144c381105a320bd91d2ac3f4c08002f20340e82423208c7d1060a440c7f02f00e064c40e60001b88c8b015c1ac0109a08407c788ad0d62780024948c3d8cd19e44e1344f81a02614c3a8740e64b0450b01683d48c06b0042682202613e1842184e24e45c004ca40e92525a4f4a49187b1a37384a0028080802541504b062250018d52500026520744c8a11602a44a350960c31260c40d0132624c0b18ec00a0203f87e1a4002652074500a9128d404a4a00109a02832c2f0451040b000899000925290f608c68dce04c24e31c27801132024719421b049c3092800083d02a4b4a49187b0463444580109a1424583589f0861380024b48c3d8d119c09a49c5686b0042683c8ef1962783000113213ca412700083d292461ec118d139d2500084d0291963c44f89e0022642788b01238c3106000083d290f608c689ce99c24e0247181404c0a4658021341042e86d0b8134311440741801580049293c7b04722e0143f87e122504b80560d200c6b90701018c1d0390564100794a0261901d8350022646d11701238c2a0260681e03b8761960026520f,
0x144e8b4132241a810c118cf0481a08701c23201c004a80108381e8230ce408aa9131b2078139820481a08701c23201c1f0350580441098800426858974192384c29151b43206f1811cc0007c0f20921ac1880213416c1b0200b20c82b82503c09cc10002f21ec0f8311cc0007b2490dc1341c0d626e0680999e13c2348600301e12c150931682307803d070030c18bb1be48cbe81105a4686e8490a261c508f51601083f84802a10c270660de6101901f04c028091860005e40681d0484640381915a038bf02e37c5389d139310398002490dc1348d03100a02020095062250018d5120234004ca45c0a91422c2fc3404981a0261d43a073001328bf0d511a158b513600a020d081a0262344f0009940a91422c2fc340128d41200c44993500a020d00009948a0680251a85ec4680501014c868d613a0c4498c300659cb61380009242691a37d32902a0741a949171a30548991417f1180084d042020030c184404c0280918606410c270660de6107300009abc87b11b0d21ec328ba0dc60c5100e2fc1547908d0f81ec460901882387301f00068d2484d37c344bfa522342746100f0441200a80a0246180017901a0741211900e1c85680e2fc0b8df14e2744e4c40e600068d248d12fe9487b11a0dc2400717e05c6f80803801860c0017904e0781285a27c4fc480a9006274998c101e0882582a1cc608a713a272348a608a1122803283300068ddf84d5e46f86897f1ee3103f8b206407c130601ae274620c619453473000050344d197f1ec82d27a494a43080717e05c6f80803801860c0017904e0781285b1202a4c114e2744e469150236260a88651845940184b0541080f81419623873000050344d197f0546f924a521f235c0717e0aa6cc510f211a1f03d88c0006f9df84d388708378d201238c3c0770ec32c001a03443dc4f8021340d0220004163e0780f25f01fc0284012a4883898605412c8f86e30600c690b6,
0x12363d8262491f01a41882c08a0c408821310398000f80921ac0280800a1008891021e0100011b5b41086a080020030c18002f20c42e8b20022642685c08800c3400f36c024718f71ec3602587e090014de8401f23e0020002365fcd10f81e20c8048e336e0044c8311ee3d8028081f23e00109a084040280000fc010201790160187318309014c190d812c1580011b2fe689240440140e8a304a20c404ae9432e62c4648e130a0f00b043020140b112f0ce4080383d0e422c1d85e022084c40011320c41485d088024719a412c104778ee1960d81018206e0a0c09860001f8020402f202c031831cc0008d97f3449207a85301238c1487a19614c030e60b810430971002264360d80961f8020400900008d97f3449217985600a020dc9b801238c6383b08a044109881da32c85164086040280160780283685d004268240e630c0dc141810001f80217901660c200002365fcd13be1e03d02399c1f014c12858004268508410b82580f027304000bc80b00c0e0c18e60001b8d10f609a12c028aa1565ac6283404c028090802cc3041981f00c02c0186801e41c0401602a6180800c3060003f0042f209c0f0250b43f07a02a0380f82a0cb13e398c104000046cbf9a21ee1200d0130a61a03a8740e60100011b1aa1002a0250b432c4f84009601805983014048c30490a261c0f17a00028cbc82006c120020fc1e60a80e19a0ac608730002360ac340021346f0dd9ba2283640083813245c004ca0dc35511a4949e910d10f60800041c09922e100b79400000ac370d544692527a5148868c259492dc4484583d07c3cc5000113242c0002b1aa944d18481ee1007d926000571aa82a0960200202a124040061830d20580a98600028cbc84000046c158d40ac2d8040041503441b0203042441b8283020008d82b1a81ac20005080158000d61a83416b04b0a63448488d001329112001aa1202b06916c244018d320e020004ca,
0x120c01c250b30da0280903d07c0d41d80113213c3201105a05c0c0420061a0079070100580a986020030c19880001f8020402f2078048e30a807c3c0770ec32c730002363dc1081a0260dc4408709800c0781808405c0698813c0882006800046cd186b03c528098831300441080213416c1b0200b21602b82503c09cc10e609800c3400f0301080b80d310000bc8320fc010200002361340f8ce1800c00e0ea1d229c408dd092144c38231980fc028f415e1383306f3080d01300a0246182903e06607c1c00601660c730000dc1343483214a5649482f1d60c00e12b25457c118cd20c01c004a80108190500615c0144483303e2280800c0642801c00601660c0017900a3983f0040800e80011b2fe0dca5013106260088210042682d8360401642c05704a078139821cc0e8260030d003c0201808405c0698800046cbf86b00a018158390a004021841002264028141960c80c04202e034c4037050604c18000fc010201790883980011b2fe1301d00a07418c1e01630c3980011b3461ac23a2c0820fc478ae09a0180590600e1285986d0140481e87206a0ec0089909e1900882d02e0600186801e010838ac0840580a986020030c18403103982083200046cbf84c0d21100303102832c059830001f8110402f21107300023668c260f60820281d063002264028141960f00b0430440402800608260c0c04202e034c4037050604201861cc0008d9a30983d8358440860881c82b0022640281607802830014196044108e630c0602101701a6201b8283021000011b3461307b06b492104048e30521e83c89b1961140011b2fe6881903f11e224048e30c40acd18cb0042682084d06436083007094314b48160780288b8011320147318607a1c8a501309800c3400f0301080b80d310000bc8310961f8020400901100011b2fe6887c04502e0600186801e010838ac0840580a81001860c2002d0221800501230c398c4000,
0x1006001ce0010020184c8020001180182c02200c000490040247181001e010010003440381a80b01c0017e0110a80186580e000684080781960380019f01e1dc6580e0006740206000c030000040060007b00e01238c0a0060521e83c8cb0040007c80c022038730004a600c1680c31000c003c901c0740580a000c78060d001802c0000901009006008000838059190160015c00c0380140015d00e01c0280016602c5680a00001004019014002548051b00180019b004038bf0050100300100b0004600503201a00c0004d00c0b8069be1cc0008e8050140147300049c0105e80400045401006004398002480001b8001830001bc068b90000008b80c17000000113016048c3003000f100281530c00c0031a00802cc1803000ef80100c30600c0031400046403819048074069880005e45680e2fc0b8df0e60105389d139004010000680061945d08e1cc2880717e2401b8c180808e17c2301b3040012486f004050658091c63947387d1b00084d03e28a2183898627a4f04205510a1c0c200e2fc0200c80f08e1f0a58061cc1180d9820005e4018000d0920020ce1800c0750e914e2046e0be1c461c118cc07e014578db06825c290330d80044c86a0b40084d0141963a04e1be0fa39c6c14510c1c4c313d2782102a8850e06100717e0102d47e0d023201c0202a03811c2f846036608002480df2a00782f00e290ac0330d8298b003412e414b08811b82f871187002264bc08324a0084d0141963a04e1be0fa39c6c14510c1c4c313d2782102a8850e06100717e010490bf98808e17c2301b3040f4720cf00092037a0e008464038190480745680e2fc0b80d8203046f873008178380c28bf01a6205b8283020012406b0060680983711021c2600301e0602101701a6200007e2f20404f0040801a00011b0100181882103e020059831cc0008d8690200247181403e0a43d07913632c0011b1f20201f88f15c1340300b,
0x106001c018020020000019c010014000002b600c75805000000ac802336014000002ae0043580d014004000b00002080680a00c03007000016000578010720040700044c00015800]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW2_sound F_3 c_K_3 11 c_Sw_3 (by decide +kernel)
def F_4 : List (List Nat) := LinkN.enc2 3 4 (LinkN.rowFun 3 f_4) (List.range (2 ^ 3))

def c_Kw_4 : List Nat := [
0x19700000410067e5b2c6833c012b0000000ce0067b3a00000000000002633800000019a00004ab37299400001270066b32003d0024c00000000037000440000000000198cbe5800003c8000000000000000003301600ca803280065800004bc98000000006480000003280000000000000c88000190060024a000063c018e0025c000000000000000634004a000000000000000000000d8018c00491920000002478b000000000001e2440090c831589006212c000061c0000006180000000000000001023e00000023c0000000ee00000000000003230b84c1e0b02000047400762cb1c00000000000008e31892c5c046eff1abf4652b18005f400008b800011662455297c0045000c389800017b005e98579005e2ef7600000000000002ea0000448000000000000000000000000002e80000446e600000018220000b2e400000000171000000000b80000000001d401101fdbcce008780000006016000bf00198000000000007400000000032800003e000d4916e11c380093000021a64002f8016db61cc000023a48e4bd860703e160000000914823d786300000016bb5002d30b0023a144646aecae8c0000213083141ed167000000000000020c000022e0a34001c574b900002cd655c00001640000209632b40e056200000008a2a984000000002c360afd780054228cc00000022602b7ae800015c38220df00ad8ac882a00000015a5b182b2ff7f21dfafc00561f6fa00001f2f80017d6a1a003dd686e0055c000000558a6f6aabd566b2002190a2958820323203840040a00814080f,
0x1007e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007dd6000000000000000000000000000000002bc0000000000000002b801f6aa000000018d4fea6d7a5480000fa003e6f3a880000adf9003e200a83cbe0ac000000000f7d3e9c0000000000000000874df77b7d9eb0053001eaf480001e8f3803cde5007900000000000000000887a42290f06021130efc600f1003c3e0000000000003c556f05577ddeee2f3b696000000001deeef71d8eb42529d5491d5205ee954aa03ca77476dce18ed767b0000075fadd5ea00001d30e8182fd2e8a982a0912800006ce873f9c000000000000073400000000001cc000000000e580000000051c0000e572401c8e38000000e30038a00e200387c20000001c100294000052090280000700000000000000041efca200002080000000485c007300000e51ca040000000037c00a31768a000004c00007200000000703400a300001c65071000000001800008027b840000006f778003593a8800706ec0000000037400dcb7c51b8006ddbcdd6e2887000350000143a16db6adb000000000da50400000006e80000017142009f96f66da006c801b1004fb6000500035ed9d7001b04d000027a004f89e7800006b40000000000000006b0ff3b9d35dac699ca793bab00001aa9c9c6ab53a8000000000001a26e00001fa6c9b6a1f5a600d396b4c00d2cd4009a9a4cf48d299265a3a300002627cd1000f600260034200004c25e00000000000000005ba0,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fe7eff4000000000000000000000000000000000000000000001f9000000000000000000000000000000000000000000000]

noncomputable def c_K_4 : List Nat := unpack 9 c_Kw_4

def c_Sw_4 : List Nat := [
0x133849c1582338c0000206b404464d00090105507d0f93406540a06b01c0000200641c020ce00f1d2240470bb0c40007c20f5f865c078e91202385d8622860107306a0001307c06941e949d3996062050ee9dc3b6002540081625500702c03249c931291ea024aa0f416400101205416ab4bb8003480e032946018434e10000dc45cb6000348170321c305a438e20000dc454b58041cc16c1e8123844f4860063765b0b58150047000039d734131899182341bcbb0041cc6c4d7800734131782472ea0c4bb9762ea000ae36232a0047e0fb000358690d459a5e4018f10d014c3d8860000a0be22345834c9802a26a004028aa3de2ac0189a1aa3109817900132911a2c2f0898bd17d2f06942f80100a2a4768ec0064e46a91a2605e0004ca446895161793200608e0750b03180018041ee10c70041cc3705d04c2040012284c49c3d4c60041cc2805c84c2020012284c4903ccb08041cc3704584c2c20012284c49c3c4c094e02e29c1e18d00e51c001c4234670cf19a344600078e90760e8f09e03be6340004c336540020e61ba47c6b9810009142624e33e524020e60b64746b9800009142624833a2c0581bd2987b4f61eb3d47f0f718d000718a41d531a000d29473a8634000fb1d274cc68000963980d802380018dd8e90720b8791500006905199c38c034c70b037a524a414702e398c61953840027698d03c008e00063763a4f49e73ca7f0a8195000690a2990386044651c40013b4df98c004054031bb1d27a0f31e43c67f0e0000348388c61c101a634e10009da6f4ca9471606f4a494832e658ca8171cc00276bc8338738ce0004ea718e619c0009c8e29cb338001381c43946700026f28c518ce0004da70ce319c0009a8e11c4338001349c138267000267380764fe0003926f4ec1fc00047cdd9d73f8000369a439e7f00040a338724ce06b02e700e394637a758e69bb3a470cd20a51cc768e29c8384002879fc,
0x10781042883b31a0008c8f96fe34c7416f00a0880608a03402c069c211a09c05011388000d89a40460ac909c629000c3602131a59c0b0e80004646a1a3498348121020066b0b01223701e0411c524a05813054002014740322cc0d4cb10202004c001b134808c1592138c520001191a868d260d20483e0b39a00966540a02e17a13ce09a5000465071210061f8908a1014044e212502c278c701c1d00d4cb0100260ace3148000464d18241f01316b86941e5980d0330440300580d384000d203817c184078e91fe6c4b39660d2518a40002329307c04d204000d207f09227c811c0022028138ba2907100006e09a3d47f8f00fa3fc0c01c1543bc54800994815138d52e40047f8530863481906800035902a2645809cb784d32e084c68041cc00107a523461182612510a1e45e1100120201705212e0008ca0515802485809010178160f825e5bcdf1c52dc5b41710b0cc0b4e2000362690271c00004658891024a440188141d63a80702406c210048082a800254201158020b7031028440b912501c0901b0281060b00c800950805058ad2da038200192dc140e203605002404154360090171f42da048e110b004700001190de6c4070cc0a40d84200000c02100a0415e6c0020301cc16c1e8123846d05f8e528c018dd81b03c054011c02e2001ceba00d44688c1af124030e1000348018dd8423f8520b616b0001a88d1180dc5c4048080bc1484b8220187080c82c0cc0b4e20001485c4e31a433812cca81405c1e80006a41c464d29950280b82582b046718d00bd00c6ec210023f85204884e3801941c1460c8170e187209e704002230d6688050a12422041f1c4290000d186b23611d161630164f88f0e308e708a40003461ac8d84744c514078e920e418a084a1c851882940192514e1963360258711c12900007c06b412124bd0182f46883a85818c278001804488891820104e49c0480805c214420280f22f0271c0,
0x12fd2a08c20a0d489d18a2a340440020ac1cc1a81a80728e0801283a31a0400981f38c0dc4614d2967f00501138800009034384690a40001a85fa541184141a913a3134046c5391004c1800095c1ce56c218991a000c2c917114074538ef05c000150286ecdedbeb85598b3d682d39525243887b0061f0011c000069006047384000150286f6b303511b44c45c9218f27e4101080728e1042883b31a520f980034803023917384000d006a2363e49480d0163d4a40000240d0e11a40006803511b1f289c8b82131a01ca3949160540078e93185841e812384604230300e8140e200637606c0f015004700b88001ec6808c06a234228078e903a3fcb41ba0f0208e288b04e028089c41140400981f38c3d45380b01a708000020e2700d21480012a43523144a89d1111b22001ca383514e48c641960f41aca80009528c434a521f013045021034228039470821441d98d00068113a491f23d4018990c64d8398063761080104e3807f0a40650705183205c3861c8279c10000a81437d59eb4c8c06b1de1fc2489f206340609793806bc1f87c1262546a09416c00c0b09d2fe424db8cb3262f0a414b3f8534560a9002014778ee0ba1b01080728e0f0208510766340b8001f25f8bdca81e00381215333c5d01881415a20c16019012020578ae000350bf17b19f2a1058bc01c090a98310282b4418790502f0881291ea024040af15c088061c20006c4d2023056484e30001a85f8bd8cf9504645486c294004028a91da3b05402100e51c1e0410a20ecc68001f25e4550180383c0550ef1520026502a1aa3a00c01c1e02a8008e82002d8d389422e6a00186c02c5bc028a80440304501a016034e108d04e028089c40006c4d2023056484e314804201ca383c0821441d98d0004647ca2b2c000c0b07c22a0880608a03402c069c22703143302d0305f8ef06c1502508b85311a09c05011388000d89a40460ac909c629008403947,
0x111a0007b11a11403c7498c2c20f4091c2302118180740a0710031bb0360780a8023805c4450b60003d88d06a11a03c748700b41581b90a1bc1e0411c50081b00580d384028089c41cc134cb8100260ac909c60006c4d21480003d8350f8232228078e91fe2e40d08b04e0007b0f80dc9252784d0d84e062818038308891321540c8008e82b22d4d19651b2258548b115c198168be100128349082c05180186c02c5bc028a80440307a80b01a70846827014044e2000362228d214804201ca383c0821441d98d0003d88d06a1f22d895111062050758ea01c338960b4012020aa02e2160008ca05416820560ae078634948000d446c7c8ad01c3302903303402c069c219a2cc048082a82b8120f32c86c8308690942002b89b2300608d84808a09c05011388518568631c2258e081002607ce314800091c8d8692f05e813a317032a07b8af01c498588cd0da00003008404824568ae0083983503527a1d80394705e0801298d2a000123a244629487b84c15a5dc5e8e1044030e106605a710001b1348388e080077aab48c8a9002014768ec294000150d49945e4419750ec4c88903016e6685888a3144b87b883062050569f5012020578ae2446acaf8030f852c7810c144704031bb0360780a8023805c48b8ef29c2a4a481618224c8b0582f217c148870020147705d0000a86a4ca2fc5ec4a00f1d22382b1b60c41340801303e7180214d31047c0580d38453056840032024040af15c25870863132704730a1014044e20000041c46814b1e01dc340322404405e0260c03504a0b6006164e01a41de2a4a481618224c8b0582f217c148870020147705d290000150d49945f8bda2729c03c749f1172068f80001f0668cf2491ec134a69733322dc6c80e0480c40a0831e60bcc68009502b4ad0043429187b94c00c6eca61fc29c06c0f015004700b88009944607c06a344468a59af07e254039470400941d18d11429c000d4,
0x10d60941d809010214420280f2588d68490fe700ce04b32a0501201d120134080a338c520288000d61241582131a01ca39831b01243f9c030c5086406a2a003c7490628212872146176188268101460101d8e60560284083e13a1201605e38802c718470b20a80086f26c5f0ce9560e6170e185f26644c940f40301d42c0831d000c4c1270c613ce087910a024040b30da33cce04b32a050358ce0826380e08b03e08ce309e00a0e4d108a3845200006b1ec144078e92081c02b037170168000f649e899248470564a0590090103d8958190581204e91326617c008883521104e0a805618c279c10062604d9190ae0e0a30180ea160418e833812cca8140d61e8c701c11607c119c613c0141c88a344000358f6412104f118d00e51c9002c032024040f62561484b8c334c670259950281ac3d18e312284a800f1d2158fb9632120dc0203b0142041f09c088710730510023a0150290b200c4f00513026c8c8180381d42c0c612c0e4d101f046718238e3016520e1057070518450000d63d904a480560ac819a220227c2487f380520138000d63d92784d07601ca382127e2801e04123a16c1d98d2f400035a094901242883c31a2a8548510142041f1c42900003591b4128b1248f615003c748700ac0dc5c05a15000104a4f4921ac7b0f80a201ca38410a20ecc68003446807c8aa0d24202b838094390a302131a2a00508107c710a41630001ac8da094589247b1a31521b00104e3800107317a0001ad04a4f4923d8230f8150038120400325b41b0282dc39ca88fd2f2218988001ac8881589e002014740890a81809d803278278004ca460e141508b0023a0150542760a42c8031160149e09e0013291123070a89c4b00e0481000c96d06c0a0b70e72a23f4bc8862620006b22244e0ac4580f1d22e8458001ec3e0792f80560ac9080063c4644682b24208ce30063761080104e3807f0a40650705183205c3861c8279c1,
0x1042018dd8423f81cca20c9366614e188d0260403503538c5b0b5892018708000210b60fc650cb1ba1dc0394705e0801298d2a0010731483480ac002274528c5168f708c130188063760f41a0123846c40d8f202a008e000044e924df06f0420845600728e0f010025074634000f71f208c2283103820c5a85d1ac1101783031a36c3b94b0e8140e20063760d0091c236206c0f015004700001a405608c3386f04c1500086e1d00a8148030fa0580b81d096000122275a28b47b8471f00e08100728e0bc0d05a016034100250746342508017c5c415814024030e1146290000120d21a88a5188f708e8247c0690460240405e1f04bcb48de0f0208e28190582301b80a0227102081d32c0400981f38c0d40394705e0682d00b01a708a402004a0e8c68004528c47b8471f01a48d81403e04c0814306a240209c6000690b882b028644c904c0aa5b4048082a80e0118ca19636c3b845062070418b50ba0982a0d608800437029006058810e802e0743e80728e0bc3482004a0e8c68da0c20a8a400004889d68a2d1ee11d0404b00c6ec23034024708f90f202a008e000044e7008c24437c1bc0a04b32a050ce07a0012a00420e082288bb1c1000e69ce9180981bc8d03b2ec0fc3b134184060511c12e229c2402b00089c6a1802f009d6717a462e065404c34068c8c20a0625d81f8762683080c0a23825c4538482582d0070ce254444188141d63a81580044e350c017804eb38bd2317032a10404c34068c8c00815e0e02402c0bc7d8048081661b4678001a8345c0ca8410024118011d02209b8570de19c3985f13218c031bb084008271c03f85204682338c1941c1460c8170e187209e7040189e00a05c0e8511306881d8000d60ac008e80541104e163052164a280728e0bc10025074634021bc11e6380e08b03e018dd842004138e01fc11a08c3283828c1902e1c30e413ce089e00a05c0e9a20a2040519c629039815800,
0x100e51c1782004a634a804a10015c9b88828c1041c02302004c0f826112004028e80a800c1701602e298b884f086144e300004269015948000091138f72fe1300a0310d00c80a06710e0983002300089c7b869236130138cf0a80dc4615d00214c1907e07c0b405011388010730d818e01ca382f040094c69500923804889e00a0e4e014800089c680f70d246c2602b05c004029721e24505597b22a22c0b82e07008c0801311a7180d0330440300580d3845208e12100089c680f72fe1a48c84f01c090200192da0d81416e084020308da17e394a308f1be300521c60aa130230040603982d83f29605c530230560f4031bb068048e11b10360780a802380000122271ee5fc3782109e4002303d180290e303000c6ec1a0123846c40d81e02a008e004b18a0600e0c41aa084270670de0982a00302c1740082a05220c7407d3a01b80002444eb442880e25a1000c8360505b82100814c5f46a09535e0ac478df0aa130020e60b60fc0394705e080c68b02a0001138275a83dcbfa0a23046922a484a6130278092ae3e87c9a10002c904a0f012108031bb0847f0a403e0cc0b4e216c2d6248061c2000690158004588283704b008398268621bc428078e90780400981f38c12c649440e670c360ad016034050113881e0411c50000481a08a3846901594800089d14a311ec138020e62804141b85600093d2504c1e612c020e609a2382d0700009252904c1ea0f00394706a62c918c832c540002311f01a52904c41e0e0031bb0600d0091c236206c0f015004700001a40560f00e0830ba358220310ce1bc130540021b87402a05200c3e81602e0741c02300009113ad145a3dc108cd0da1843484a10015c4d918030120a300e080064048082a8084120f316e36457806376108091fc0440cc0d00b01a4348702d124030e101d08a09c05011388520001802f009cbd2317023dc26869078038660523302c800006010811018af,
0x105822805007000090078002a4028d202b01811c161c20000908d80727c478929a502004c469c6300490128200746340d033044030b880b01a7080001102e074d202b2900011322d1ee4680183804c08411810026234e301a0660880608a016034e1000348520d2971056044038830d003c028e814a10c690031340b0000240540280504617e394a30740a0710600a438c0c0031bb0360780a8023801dca59b1046228158009944691686f022004298320003586a0d05ac03c07024080064228db06c0a0b7042010074308da11e37c2a84c0083986e8001ee91526a4e4a6131d180a0020149809a2f00e44987c0e2008e00431a40c83410f0a0710001a4056030239c20008986a0272f046c039f806a1a8078e90780400981f38c060008870ce1381302100a3a0018140861440206c15a3980380b01a028089c40000481a1c23480aca40160722281380004889c16001112180000d01ac3516d0210020141c8890c00980f8130201343114838c0006811b0d21246a0271e2060078e93f67e8fc8c71b01247009113c700a40ad056004028390a60c83f018114000680f60d21241581401e3a45682b1141c02b037170168000f649293c238070ec6404f0ab00253c441aa0580ec1f83000c6ec0d81e02a008e01712960b89d0230560600a0430a20140b81d00e0840002444e3dc13966300650128200746341182708a12c05011388520001b13480ac908000483dd162d7234464171af07e254a582b00089c7c4ca2348a88c02c000548d202b05a0f8e20000568b08d81822834c2880302c0600e09400e20c7401703a000122271ee0a81080129e14c1907e0003406b17e45a0ac0a09f0aa3f8688011e23105591a0901141380a022710248e01222780280302c05c530d31860cc0d00b01a708b884f086144e000004269015948028000122271ee5fc038090101781608c06e028089c40a425c618d30da33c839b5008398a1187,
0x1006004010000080000008a0080007b000000140878023886901580c08e004e10002360102c80501e0011380100201c0302a0080a4002d100a3a002808000354031d100c002658050fc01401000056020af00500035c0384400a000688042360100018100c2700100f000b580289d00403c00380008010529391140140022c0040083887b0140e4079c00006901582d07c7100022c2360141c08b31c070038050460400988d38c0681982201802c069c2000690a41a52e20ac070009943dc8d004012020aa99b0662801e8123842d0cf8f725c5a8dc97037e7140881d08a3703a050388154d70040603986b9840f60280794b0460ac230063766c40d81e02a008e00009943dc8d06f01c038968400320d81416e0012a10520101004474007002560430fc1f6002652cd0143443d80f13c0006b02b00e0105618218e52c5289a046398500332b40f4091c20981547f0d113c0043702a0880a49a84600c6ec0d81e02a008e01710560b89d003]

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
theorem f_1_eq : (fun x : Fin 5 → Bool => f_0 (insertBit ⟨3, by omega⟩ false x)) = f_1 := by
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
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), (fun k : Fin 3 => (2 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), (fun k : Fin 3 => (2 : ℕ).testBit k.val), by decide⟩
    5
    (by rw [f_3_eq]; intro t ht; have := lower_3 t ht; omega)
    (by rw [f_4_eq]; intro t ht; have := lower_4 t ht; omega)
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 f_1 t → 8 ≤ t := by
  exact size_ge_add_one_of_restrict f_1 ⟨3, by omega⟩ true
    ⟨(fun k : Fin 4 => (11 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (2 : ℕ).testBit k.val), by decide⟩
    7 (by rw [f_2_eq]; exact lower_2)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 f_0 t → 9 ≤ t := by
  exact size_ge_add_one_of_restrict f_0 ⟨3, by omega⟩ false
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (2 : ℕ).testBit k.val), by decide⟩
    8 (by rw [f_1_eq]; exact lower_1)

end PEqualNP.Outside.V_meta_126372__k9.Helpers

theorem PEqualNP.Outside.V_meta_126372__k9 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18403114820949573484 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18403114820949573484 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126372__k9.Helpers.upperHalf, PEqualNP.Outside.V_meta_126372__k9.Helpers.lower_0⟩
