import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30181_aux

theorem stay (M : List (List Nat)) (S : Finset Nat) (s : Nat) (hs : s ∈ S)
    (step : ∀ v ∈ S, ∃ w ∈ S, w ∈ M.getD v []) :
    ∃ p : Nat → Nat, p 0 = s ∧ (∀ i, p i ∈ S) ∧
      ∀ i, p (i+1) ∈ M.getD (p i) [] := by
  classical
  let next (v : S) : S := ⟨(step v v.property).choose, (step v v.property).choose_spec.1⟩
  let seq : Nat → S := fun i => Nat.rec ⟨s,hs⟩ (fun _ v => next v) i
  refine ⟨fun i => (seq i).val, rfl, fun i => (seq i).property,
    ?_⟩
  intro i
  change (next (seq i)).val ∈ M.getD (seq i).val []
  exact (step (seq i).val (seq i).property).choose_spec.2

theorem separate (M : List (List Nat)) (S T : Finset Nat) (hs : 3 ∈ S) (ht : 10 ∈ T)
    (hd : ∀ x ∈ S, x ∉ T)
    (ss : ∀ v ∈ S, ∃ w ∈ S, w ∈ M.getD v [])
    (st : ∀ v ∈ T, ∃ w ∈ T, w ∈ M.getD v []) :
    ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 10 ∧
      (∀ i, p (i+1) ∈ M.getD (p i) [] ∧ q (i+1) ∈ M.getD (q i) []) ∧
      ∀ i j, p i ≠ q j := by
  obtain ⟨p,hp,sp,ep⟩ := stay M S 3 hs ss
  obtain ⟨q,hq,sq,eq⟩ := stay M T 10 ht st
  exact ⟨p,q,hp,hq,fun i => ⟨ep i,eq i⟩,fun i j h => hd _ (sp i) (h.symm ▸ sq j)⟩

abbrev Lit := Nat × Bool
def flip (l : Lit) : Lit := (l.1,!l.2)
def sat (A : Nat → Bool) (C : List Lit) := ∃ l ∈ C, A l.1 = l.2

def rup (db : Nat → List Lit) (k : Nat) (fs : List Lit) : List Nat → Bool
  | [] => false
  | j :: js =>
    if j < k then
      match (db j).filter (fun l => !fs.contains l) with
      | [] => true
      | [l] => rup db k (flip l :: fs) js
      | _ => false
    else false

theorem rupFalse (db : Nat → List Lit) (A : Nat → Bool) (k : Nat)
    (prev : ∀ j < k, sat A (db j)) (trail : List Nat) (fs : List Lit)
    (hf : ∀ l ∈ fs, A l.1 ≠ l.2) (h : rup db k fs trail = true) : False := by
  induction trail generalizing fs with
  | nil => simp [rup] at h
  | cons j js ih =>
    simp only [rup] at h
    split at h
    · rename_i hj
      obtain ⟨l,hl,he⟩ := prev j hj
      have hn : l ∉ fs := fun hm => hf l hm he
      have hm : l ∈ (db j).filter (fun x => !fs.contains x) := by simp [hl,hn]
      split at h
      · rename_i eq
        rw [eq] at hm
        exact List.not_mem_nil hm
      · rename_i x eq
        rw [eq] at hm
        have lx : l = x := List.mem_singleton.mp hm
        subst x
        apply ih _ _ h
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · simp [flip,he]
        · exact hf z hz
      · contradiction
    · contradiction

theorem rupSat (db : Nat → List Lit) (A : Nat → Bool) (k : Nat)
    (prev : ∀ j < k, sat A (db j)) (trail : List Nat) (h : rup db k (db k) trail = true) :
    sat A (db k) := by
  by_contra hn
  exact rupFalse db A k prev trail (db k) (fun l hl he => hn ⟨l,hl,he⟩) h

def graph : List (List Nat) := [[7, 8], [2, 9], [10, 11], [4, 12], [5, 13], [0, 6], [0, 14], [1, 2, 8], [1, 2], [2, 3], [3, 4, 11], [3, 4], [4, 5], [5, 6], [0, 1]]
def rawCChunk0 : Array (List Nat) := #[[30,36,38,40,42,44,46,50,52,54,56,58],[60,62,66,68,70,72,74,76,78,84,86,88],[120,122,124,126,132,134,136,138,140,142,144,148],[152,154,156,158,164,166,168,170,172,174,176,178],[182,184,186,188,190,194,196,198,200,202,204,206],[330,332,334,340,342,344,346,348,350,354,356,358],[390,392,394,396,398,404,406,408,410,412,414,418],[424,426,428,430,432,434,436,438,440,442,444,446],[31,349],[37,349],[39,349],[41,349],[43,349],[45,349],[47,349],[51],[53,439],[55,349],[57,349],[59,349],[61,351],[63,351],[67,351],[69,351],[71,351],[73,351],[75,351],[77,351],[79,351],[85,351],[87,351],[89,351]]
def rawCChunk1 : Array (List Nat) := #[[121,155,357],[121,171,357],[121,173,357],[121,177,357],[123,357],[125],[127,357],[133,155,357],[133,171,357],[133,173,357],[133,177,357],[135,357],[137,357],[139,357],[141],[143],[145,357],[149,155,357],[149,171,357],[149,173,357],[149,177,357],[149,343],[153,357],[157,357],[159,357],[165,357],[167,357],[169,357],[175,357],[179,357],[183,359],[185]]
def rawCChunk2 : Array (List Nat) := #[[187,359],[189,359],[191,359],[195,359],[197,359],[199,359],[201],[203],[205,359],[207,359],[331],[333,427],[333,429],[333,431],[333,433],[333,439],[333,445],[333,447],[335],[341],[343,393],[343,397],[343,399],[343,405],[343,407],[343,409],[343,415],[343,419],[345],[347],[349,427],[349,429]]
def rawCChunk3 : Array (List Nat) := #[[349,431],[349,433],[349,445],[349,447],[355],[391],[395],[411],[413],[425],[435],[437],[441],[443],[351],[155,357],[177,120,357],[133,176,168,357],[333],[359],[349],[343],[149,176],[176],[]]
def rawC (i : Nat) : List Nat := (if i < 64 then (if i < 32 then rawCChunk0 else rawCChunk1) else (if i < 96 then rawCChunk2 else rawCChunk3))[i%32]?.getD []
def leftEdgesChunk0 : Array (List Nat) := #[[49,65,75,7,106,15],[49,65,75,7,106,18],[49,65,75,7,106,19],[49,65,75,7,106,20],[49,65,75,7,106,21,90],[49,65,75,7,106,22],[49,65,75,7,106,23,121],[57,185,75,7,107,41,168],[57,185,75,7,106,26,168],[49,65,75,7,106,27,184],[49,65,75,7,106,28,200],[49,65,75,7,106,29,210],[49,65,75,7,106,17,30],[49,65,75,7,106,17,31],[49,65,75,7,106,17,33],[49,65,75,7,106,17,34],[49,65,75,7,106,17,35],[49,65,75,7,106,17,36,90],[49,65,75,7,106,17,37],[49,65,75,7,106,17,38,121],[49,65,75,7,106,17,39,137],[49,65,75,7,106,17,42,184],[49,65,75,7,106,17,43,200],[49,65,75,7,106,17,44,210],[49,60,7,106,24,138],[49,60,7,106,24,138],[49,60,7,106,24,138],[49,60,7,106,24,138],[49,61,24,138],[57,185,75,7,106,24,138],[49,63],[49,66,90,7,106,24,138]]
def leftEdgesChunk1 : Array (List Nat) := #[[49,66,90,7,106,24,138],[49,66,90,7,106,24,138],[49,66,90,7,106,24,138],[49,67,106,24,138],[49,68,121,24,138],[49,69,138],[57,185,75,7,106,17,41,168],[57,185,75,7,106,24,138],[49,72,184],[49,74,210,7,106,24,138],[49,74,210,7,106,24,138],[49,74,210,7,106,24,138],[49,74,210,7,106,24,138],[49,74,211,24,138],[49,65,76,24,138],[49,65,78],[49,65,79],[49,65,82,106,24,138],[49,65,83,121,24,138],[49,65,84,138],[49,65,87,184],[49,65,89,211,24,138],[49,65,81,91,24,138],[57,185,75,7,106,24,138],[49,65,81,93],[49,65,81,94],[49,65,81,95],[49,65,81,97,106,24,138],[49,65,81,98,121,24,138],[49,65,81,99,138],[57,185,75,7,106,17,41,168],[57,185,75,7,106,24,138]]
def leftEdgesChunk2 : Array (List Nat) := #[[49,65,81,102,184],[49,65,81,103,200],[49,65,81,104,211,24,138],[49,65,81,104,213],[49,65,81,104,214],[49,65,81,104,215],[49,65,81,104,216],[49,65,81,104,219,138],[49,65,81,104,222,184],[49,65,81,104,223,200],[49,65,75,7,106,24,138],[49,73,201,104,211,24,138],[49,73,196,24,138],[49,73,198],[49,73,199],[49,73,202,106,24,138],[49,73,203,121,24,138],[49,73,204,138],[49,73,207,184],[49,73,209,211,24,138],[49,65,75,8,121,24,138],[49,65,75,7,106,24,138],[49,65,81,104,213],[49,65,81,104,214],[49,65,81,104,215],[49,65,81,104,216],[49,65,81,104,222,184],[49,65,81,104,223,200],[49,73,201,104,211,24,138],[57,185,81,104,211,24,138],[57,185,75,7,106,24,138],[57,185,75,7,106,17,41,168]]
def leftEdgesChunk3 : Array (List Nat) := #[[57,185,75,7,106,24,138],[57,185,75,7,106,24,138],[57,185,75,8,121,24,138],[57,185,75,7,106,24,138],[57,185,75,7,106,17,41,168],[57,185,75,7,106,24,138]]
def leftEdges (i : Nat) : List Nat := (if i < 64 then (if i < 32 then leftEdgesChunk0 else leftEdgesChunk1) else (if i < 96 then leftEdgesChunk2 else leftEdgesChunk3))[i%32]?.getD []
def rightEdgesChunk0 : Array (List Nat) := #[[161,174,137,40],[161,174,137,40],[161,174,137,40],[161,174,137,40],[161,174,137,40],[161,174,137,40],[161,174,137,40],[154,73,201,104,211,25],[154,73,201,104,219,137,40],[161,174,137,40],[161,174,137,40],[161,174,137,40],[161,175],[161,175],[161,175],[161,175],[161,175],[161,175],[161,175],[161,175],[161,175],[161,175],[161,175],[161,175],[161,178,200,77,40],[161,178,200,85],[161,178,200,86],[161,178,200,88],[161,178,200,75,7,107,40],[154,62,40],[161,178,200,75,7,106,17,40],[161,178,200,77,40]]
def rightEdgesChunk1 : Array (List Nat) := #[[161,178,200,85],[161,178,200,86],[161,178,200,88],[161,178,200,75,8,122,40],[161,178,200,75,7,107,40],[161,178,200,75,7,106,17,40],[154,70],[154,71,169],[161,178,200,75,7,106,17,40],[161,178,200,77,40],[161,178,200,85],[161,178,200,86],[161,178,200,88],[161,171,90,7,107,40],[161,178,201,90,7,107,40],[161,178,201,90,7,106,17,40],[161,178,201,90,7,106,17,40],[161,178,201,90,8,122,40],[161,178,201,90,7,107,40],[161,178,201,90,7,106,17,40],[161,178,201,90,7,106,17,40],[161,178,201,90,7,107,40],[161,179,210,7,107,40],[154,73,201,92,40],[161,179,210,7,106,17,40],[161,179,210,7,106,17,40],[161,179,210,7,106,17,40],[161,179,210,8,122,40],[161,179,210,7,107,40],[161,179,210,7,106,17,40],[154,73,201,100],[154,73,201,101,169]]
def rightEdgesChunk2 : Array (List Nat) := #[[161,179,210,7,106,17,40],[161,179,210,7,106,17,40],[161,165,7,107,40],[161,166,17,40],[161,166,17,40],[161,166,17,40],[161,166,17,40],[161,166,17,40],[161,166,17,40],[161,166,17,40],[161,167,40],[161,170,75,7,107,40],[161,171,90,7,107,40],[161,171,90,7,106,17,40],[161,171,90,7,106,17,40],[161,171,90,8,122,40],[161,171,90,7,107,40],[161,171,90,7,106,17,40],[161,171,90,7,106,17,40],[161,171,90,7,107,40],[161,172,107,40],[161,173,122,40],[161,174,137,40],[161,174,137,40],[161,174,137,40],[161,174,137,40],[161,174,137,40],[161,174,137,40],[161,177,185,75,7,107,40],[154,73,195,7,107,40],[154,73,197,40],[154,73,205]]
def rightEdgesChunk3 : Array (List Nat) := #[[154,73,206,169],[154,73,201,104,212,40],[154,73,201,104,217,107,40],[154,73,201,104,218,122,40],[154,73,201,104,220],[154,73,201,104,221,169]]
def rightEdges (i : Nat) : List Nat := (if i < 64 then (if i < 32 then rightEdgesChunk0 else rightEdgesChunk1) else (if i < 96 then rightEdgesChunk2 else rightEdgesChunk3))[i%32]?.getD []
def trailChunk0 : Array (List Nat) := #[[20,21,22,23,24,25,26,27,28,29,30,31,1],[32,36,37,38,39,43,44,45,46,47,48,49,2],[36,37,38,42,43,44,45,46,47,48,52,2],[39,40,41,54,55,56,57,58,60,61,3],[75,76,77,78,79,80,81,105,106,107,108,109,7],[62,63,64,65,66,67,68,69,70,71,72,73,4],[8,9,10,11,12,13,14,15,17,18,19,94,95,96,97,98,99,105,106,107,108,109,0,7,16],[84,85,86,87,88,89,90,91,101,102,103,104,6],[53,74,82,83,92,93,100,110,114,115,116,5,49,50,51,54,55,56,57,58,59,60,61,3],[37,46,47,74,82,83,92,93,100,110,114,115,116,117,118,5,36,38,43,44,45,48,54,55,56,57,58,59,60,61,111,113,2,33,34,3],[74,82,83,92,93,100,110,114,115,116,117,119,5,35,112]]
def trail (i : Nat) : List Nat := trailChunk0[i%32]?.getD []
def vertex : Array Nat := #[1, 2, 4, 5, 6, 11, 13, 14]
def rowCount := 8
def baseCount := 110
def totalCount := 121
def decode (n : Nat) : Lit := (n/2,decide (n%2=0))
def db (j : Nat) := (rawC j).map decode
def assigned (M : List (List Nat)) (e : Nat) : Bool := decide (e%15 ∈ M.getD (e/15) [])
def sources (es : List Nat) := (es.map (· / 15)).toFinset
def validEdges (cs es : List Nat) : Bool := es.all (fun e =>
  decide (e/15 < 15) && decide (e%15 ∈ sources es) &&
    (decide (e%15 ∈ graph.getD (e/15) []) || cs.contains (2*e+1)))
def witnessOK (i : Nat) : Bool :=
  let p := leftEdges (i-rowCount)
  let q := rightEdges (i-rowCount)
  decide (3 ∈ sources p) && decide (10 ∈ sources q) &&
    decide (Disjoint (sources p) (sources q)) && validEdges (rawC i) p && validEdges (rawC i) q
def target (M : List (List Nat)) :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 10 ∧
    (∀ i, p (i+1) ∈ M.getD (p i) [] ∧ q (i+1) ∈ M.getD (q i) []) ∧ ∀ i j, p i ≠ q j
theorem stepsFrom (M : List (List Nat)) (incl : ∀ v < 15, ∀ w ∈ graph.getD v [], w ∈ M.getD v [])
    (i : Nat) (hn : ¬sat (assigned M) (db i)) (es : List Nat) (ok : validEdges (rawC i) es = true) :
    ∀ v ∈ sources es, ∃ w ∈ sources es, w ∈ M.getD v [] := by
  intro v hv
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  have h := List.all_eq_true.mp ok e he
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
  refine ⟨e%15,h.1.2,?_⟩
  rcases h.2 with hg | hc
  · exact incl _ h.1.1 _ hg
  · by_contra absent
    apply hn
    refine ⟨decode (2*e+1),List.mem_map.mpr ⟨_,hc,rfl⟩,?_⟩
    have q : (2*e+1)/2=e := by omega
    have r : (2*e+1)%2=1 := by omega
    simp [decode,q,r,assigned]
    exact absent
theorem witnessForces (M : List (List Nat)) (incl : ∀ v < 15, ∀ w ∈ graph.getD v [], w ∈ M.getD v [])
    (i : Nat) (ok : witnessOK i = true) (hn : ¬target M) : sat (assigned M) (db i) := by
  by_contra hc
  apply hn
  simp only [witnessOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact separate M _ _ ok.1.1.1.1 ok.1.1.1.2 (fun _ hx => Finset.disjoint_left.mp ok.1.1.2 hx)
    (stepsFrom M incl i hc _ ok.1.2) (stepsFrom M incl i hc _ ok.2)
def rowOK (i : Nat) : Bool :=
  let v := vertex[i]?.getD 15
  decide (v < 15) && decide ((graph.getD v []).toFinset.card < 3) &&
    (List.range 15).all (fun w => decide (w=v) || decide (w ∈ graph.getD v []) ||
      (rawC i).contains (2*(15*v+w)))
theorem rowForces (M : List (List Nat)) (legal : ∀ v < 15, (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧
    3 ≤ (M.getD v []).toFinset.card) (i : Nat) (ok : rowOK i = true) : sat (assigned M) (db i) := by
  let v := vertex[i]?.getD 15
  change (decide (v<15) && decide ((graph.getD v []).toFinset.card<3) && _) = true at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨hl,hd⟩ := legal v ok.1.1
  by_contra hn
  have sub : (M.getD v []).toFinset ⊆ (graph.getD v []).toFinset := by
    intro w hw
    have hm := List.mem_toFinset.mp hw
    have ⟨hb,hne⟩ := hl w hm
    by_contra ng
    have hg : w ∉ graph.getD v [] := fun h => ng (List.mem_toFinset.mpr h)
    have h := List.all_eq_true.mp ok.2 w (List.mem_range.mpr hb)
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
    have hc : 2*(15*v+w) ∈ rawC i := h.resolve_left (fun hyp => hyp.elim hne hg)
    apply hn
    let e := 15*v+w
    have ha : e/15=v := by dsimp [e]; omega
    have hr : e%15=w := by dsimp [e]; omega
    refine ⟨decode (2*e), List.mem_map.mpr ⟨_,hc,rfl⟩,?_⟩
    simp only [decode, Nat.mul_div_cancel_left _ (by decide : 0 < 2), Nat.mul_mod_right, decide_true, assigned, ha, hr, decide_eq_true_eq]
    all_goals first | exact hm | simpa [decode,assigned,ha,hr] using hm
  have hcard := Finset.card_le_card sub
  have hsmall := ok.1.2
  omega
def okAt (i : Nat) : Bool :=
  if i < rowCount then rowOK i else if i < baseCount then witnessOK i else
    rup db i (db i) (trail (i-baseCount))
theorem finish (hOK : ∀ i < totalCount, okAt i = true) (hEmpty : db (totalCount-1) = [])
    (M : List (List Nat)) (incl : ∀ v < 15, ∀ w ∈ graph.getD v [], w ∈ M.getD v [])
    (legal : ∀ v < 15, (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) :
    target M := by
  by_contra hn
  have allSat (i : Nat) : i < totalCount → sat (assigned M) (db i) := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi
      have h := hOK i hi
      unfold okAt at h
      split at h
      · exact rowForces M legal i h
      · split at h
        · exact witnessForces M incl i h hn
        · exact rupSat db (assigned M) i (fun j hj => ih j hj (Nat.lt_trans hj hi)) _ h
  have h := allSat (totalCount-1) (by decide)
  rw [hEmpty] at h
  obtain ⟨_,hm,_⟩ := h
  exact List.not_mem_nil hm

def piece (a n : Nat) := (List.range n).all (fun j => okAt (a+j))
theorem leaf {a n} (h : piece a n = true) (i : Nat) (lo : a ≤ i) (hi : i < a+n) : okAt i = true := by
  have hh := List.all_eq_true.mp h (i-a) (List.mem_range.mpr (by omega))
  simpa only [show a+(i-a)=i by omega] using hh
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem c0 : piece 0 8 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem c8 : piece 8 8 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem c16 : piece 16 8 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem c24 : piece 24 8 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem c32 : piece 32 8 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem c40 : piece 40 8 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem c48 : piece 48 8 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem c56 : piece 56 8 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem c64 : piece 64 8 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem c72 : piece 72 8 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem c80 : piece 80 8 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem c88 : piece 88 8 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem c96 : piece 96 8 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem c104 : piece 104 8 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem c112 : piece 112 8 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem c120 : piece 120 1 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem checked (i : Nat) (hi : i < totalCount) : okAt i = true := by
  change i < 121 at hi
  exact if h : i < 64 then if h : i < 32 then if h : i < 16 then if h : i < 8 then leaf c0 i (by omega) (by omega) else leaf c8 i (by omega) (by omega) else if h : i < 24 then leaf c16 i (by omega) (by omega) else leaf c24 i (by omega) (by omega) else if h : i < 48 then if h : i < 40 then leaf c32 i (by omega) (by omega) else leaf c40 i (by omega) (by omega) else if h : i < 56 then leaf c48 i (by omega) (by omega) else leaf c56 i (by omega) (by omega) else if h : i < 96 then if h : i < 80 then if h : i < 72 then leaf c64 i (by omega) (by omega) else leaf c72 i (by omega) (by omega) else if h : i < 88 then leaf c80 i (by omega) (by omega) else leaf c88 i (by omega) (by omega) else if h : i < 112 then if h : i < 104 then leaf c96 i (by omega) (by omega) else leaf c104 i (by omega) (by omega) else if h : i < 120 then leaf c112 i (by omega) (by omega) else leaf c120 i (by omega) (by omega)
end PEqualNP.Outside.L_lib_30181_aux

theorem PEqualNP.Outside.L_lib_30181 :
let N : List (List ℕ) := [[7, 8], [2, 9], [10, 11], [4, 12], [5, 13], [0, 6], [0, 14], [1, 2, 8], [1, 2], [2, 3], [3, 4, 11], [3, 4], [4, 5], [5, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ h
  exact PEqualNP.Outside.L_lib_30181_aux.finish PEqualNP.Outside.L_lib_30181_aux.checked (by decide +kernel) M (fun v hv => (h v hv).1) (fun v hv => (h v hv).2)
