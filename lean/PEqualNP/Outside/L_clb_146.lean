import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_146.Residual

abbrev V := BitVec 16

def a : V := 311

def b : V := 1600

def core : List V := [15,112,1792,4369,546,1092]

def base : Finset V := core.toFinset

def operation (x y z : V) : Prop := z = x &&& y ∨ z = x ||| y


def goals : Finset V := {a, b}

def Live : ℕ → Finset V → Prop
  | 0, s => s = goals
  | k+1, s => Live k s ∨ ∃ x y z r, x ≠ y ∧ operation x y z ∧ z ∉ s ∧
      s = insert x (insert y r) ∧ Live k (insert z r)

lemma live_pad {k l : ℕ} {s : Finset V} (h : Live k s) (hle : k ≤ l) : Live l s := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

lemma live_first {k : ℕ} {s : Finset V} (h : Live (k+1) s) :
    s = goals ∨ ∃ x y z r, x ≠ y ∧ operation x y z ∧ z ∉ s ∧
      s = insert x (insert y r) ∧ Live k (insert z r) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with h | h
    · rcases ih h with h | ⟨x, y, z, r, hxy, hop, hz, hs, hl⟩
      · exact .inl h
      · exact .inr ⟨x, y, z, r, hxy, hop, hz, hs, .inl hl⟩
    · exact .inr h

lemma live_card {k : ℕ} {s : Finset V} (h : Live k s) : s.card ≤ k+2 := by
  induction k generalizing s with
  | zero =>
    change s = goals at h
    subst s
    decide
  | succ k ih =>
    rcases h with h | ⟨x, y, z, r, _, _, hz, rfl, h⟩
    · have := ih h
      omega
    · have hzr : z ∉ r := fun hz' => hz (by simp [hz'])
      have h' := ih h
      rw [Finset.card_insert_of_notMem hzr] at h'
      have h₁ := Finset.card_insert_le x (insert y r)
      have h₂ := Finset.card_insert_le y r
      omega



def Separates (u v : Fin 16) (x : V) : Prop :=
  x.getLsbD u.val = true ∧ x.getLsbD v.val = false

lemma op_separates {u v : Fin 16} {x y z : V} (ho : operation x y z) (h : Separates u v z) :
    Separates u v x ∨ Separates u v y := by
  rcases ho with rfl | rfl <;> revert h <;>
    simp only [Separates, BitVec.getLsbD_and, BitVec.getLsbD_or] <;>
    cases x.getLsbD u.val <;> cases x.getLsbD v.val <;>
    cases y.getLsbD u.val <;> cases y.getLsbD v.val <;> simp

lemma live_separates {k : ℕ} {s : Finset V} (u v : Fin 16)
    (g : Separates u v a ∨ Separates u v b) (h : Live k s) : ∃ z ∈ s, Separates u v z := by
  induction k generalizing s with
  | zero =>
    change s = goals at h
    subst s
    rcases g with h | h
    · exact ⟨a, by simp [goals], h⟩
    · exact ⟨b, by simp [goals], h⟩
  | succ k ih =>
    rcases h with h | ⟨x, y, z, r, _, ho, _, rfl, h⟩
    · exact ih h
    · obtain ⟨q, hq, hsep⟩ := ih h
      rcases Finset.mem_insert.mp hq with rfl | hq
      · rcases op_separates ho hsep with hx | hy
        · exact ⟨x, by simp, hx⟩
        · exact ⟨y, by simp, hy⟩
      · exact ⟨q, by simp [hq], hsep⟩




lemma forced_input (x : V) (hx : x ∈ base) :
    ∃ u v, (Separates u v a ∨ Separates u v b) ∧
      ∀ z ∈ base, Separates u v z → z = x := by
  have aux (u v : Fin 16) (x : V)
      (h : ∀ i : Fin 6, Separates u v (core.getD i.val 0) → core.getD i.val 0 = x) :
      ∀ z ∈ base, Separates u v z → z = x := by
    intro z hz hs
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hz)
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      using h ⟨i, hi⟩ (by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using hs)
  simp only [base, core, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, 12, by unfold Separates; decide, aux 0 12 _ (by unfold Separates; decide)⟩
  · exact ⟨4, 12, by unfold Separates; decide, aux 4 12 _ (by unfold Separates; decide)⟩
  · exact ⟨8, 12, by unfold Separates; decide, aux 8 12 _ (by unfold Separates; decide)⟩
  · exact ⟨0, 3, by unfold Separates; decide, aux 0 3 _ (by unfold Separates; decide)⟩
  · exact ⟨1, 3, by unfold Separates; decide, aux 1 3 _ (by unfold Separates; decide)⟩
  · exact ⟨2, 3, by unfold Separates; decide, aux 2 3 _ (by unfold Separates; decide)⟩

lemma live_from_core {k : ℕ} {s : Finset V} (hs : s ⊆ base) (h : Live k s) : Live k base := by
  suffices s = base by rwa [this] at h
  apply Finset.Subset.antisymm hs
  intro x hx
  obtain ⟨u, v, g, hu⟩ := forced_input x hx
  obtain ⟨z, hz, hv⟩ := live_separates u v g h
  exact (hu z (hs hz) hv) ▸ hz




end PEqualNP.Outside.L_clb_146.Residual

namespace PEqualNP.Outside.L_clb_146.Residual

def cutUV (i : Fin 54) : Fin 16 × Fin 16 :=
  ([(0,3),(0,6),(0,9),(0,10),(0,12),(1,3),(1,6),(1,9),(1,10),(1,12),(2,3),(2,6),(2,9),(2,10),(2,12),(4,3),(4,6),(4,9),(4,10),(4,12),(5,3),(5,6),(5,9),(5,10),(5,12),(8,3),(8,6),(8,9),(8,10),(8,12),(6,0),(6,1),(6,2),(6,3),(6,4),(6,5),(6,8),(6,12),(9,0),(9,1),(9,2),(9,3),(9,4),(9,5),(9,8),(9,12),(10,0),(10,1),(10,2),(10,3),(10,4),(10,5),(10,8),(10,12)] : List (Fin 16 × Fin 16)).getD i.val (0,0)

def semanticCode (x : V) : BitVec 54 :=
  (BitVec.ofBoolListLE (List.ofFn (fun i : Fin 54 =>
    x.getLsbD (cutUV i).1.val && !x.getLsbD (cutUV i).2.val))).setWidth 54

lemma semanticCode_spec (x : V) (i : Fin 54) :
    (semanticCode x).getLsbD i.val = true ↔ Separates (cutUV i).1 (cutUV i).2 x := by
  simp only [semanticCode, BitVec.getLsbD_setWidth, i.isLt, decide_true, Bool.true_and,
    BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
    dif_pos i.isLt, Option.getD_some]
  simp [Separates]

def nibble (x : V) (q : Fin 4) : BitVec 4 := (x >>> (4*q.val)).setWidth 4

def chunk (table : List (List (BitVec 54))) (q : Fin 4) (t : BitVec 4) : BitVec 54 :=
  (table.getD q.val []).getD t.toNat 0

def expand (table : List (List (BitVec 54))) (x : V) : BitVec 54 :=
  chunk table 0 (nibble x 0) ||| chunk table 1 (nibble x 1) |||
    chunk table 2 (nibble x 2) ||| chunk table 3 (nibble x 3)

def tableSource : List (List (BitVec 54)) := [[0,31,992,1023,31744,31775,32736,32767,0,31,992,1023,31744,31775,32736,32767],[0,1015808,32505856,33521664,273804165120,273805180928,273836670976,273837686784,0,1015808,32505856,33521664,273804165120,273805180928,273836670976,273837686784],[0,1040187392,70093866270720,70094906458112,17944029765304320,17944030805491712,18014123631575040,18014124671762432,0,1040187392,70093866270720,70094906458112,17944029765304320,17944030805491712,18014123631575040,18014124671762432],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
lemma source_chunk_0 : ∀ (t : BitVec 4) (i : Fin 54),
    (chunk tableSource 0 t).getLsbD i.val =
      (decide ((cutUV i).1.val / 4 = 0) && t.getLsbD ((cutUV i).1.val % 4)) := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
lemma source_chunk_1 : ∀ (t : BitVec 4) (i : Fin 54),
    (chunk tableSource 1 t).getLsbD i.val =
      (decide ((cutUV i).1.val / 4 = 1) && t.getLsbD ((cutUV i).1.val % 4)) := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
lemma source_chunk_2 : ∀ (t : BitVec 4) (i : Fin 54),
    (chunk tableSource 2 t).getLsbD i.val =
      (decide ((cutUV i).1.val / 4 = 2) && t.getLsbD ((cutUV i).1.val % 4)) := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
lemma source_chunk_3 : ∀ (t : BitVec 4) (i : Fin 54),
    (chunk tableSource 3 t).getLsbD i.val =
      (decide ((cutUV i).1.val / 4 = 3) && t.getLsbD ((cutUV i).1.val % 4)) := by decide +kernel

lemma expand_source (x : V) (i : Fin 54) :
    (expand tableSource x).getLsbD i.val = x.getLsbD (cutUV i).1.val := by
  simp only [expand,BitVec.getLsbD_or,source_chunk_0,source_chunk_1,source_chunk_2,source_chunk_3]
  generalize (cutUV i).1 = v
  fin_cases v <;> simp [nibble]

def tableDestination : List (List (BitVec 54)) := [[0,70644695826432,141289391652864,211934087479296,282578783305728,353223479132160,423868174958592,494512870785024,565157601248289,635802297074721,706446992901153,777091688727585,847736384554017,918381080380449,989025776206881,1059670472033313],[0,1130315133222912,2260630266445824,3390945399668736,69273666,1130315202496578,2260630335719490,3390945468942402,0,1130315133222912,2260630266445824,3390945399668736,69273666,1130315202496578,2260630335719490,3390945468942402],[0,4521260532891648,138547332,4521260671438980,277094664,4521260809986312,415641996,4521260948533644,0,4521260532891648,138547332,4521260671438980,277094664,4521260809986312,415641996,4521260948533644],[0,9042521619972624,0,9042521619972624,0,9042521619972624,0,9042521619972624,0,9042521619972624,0,9042521619972624,0,9042521619972624,0,9042521619972624]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
lemma destination_chunk_0 : ∀ (t : BitVec 4) (i : Fin 54),
    (chunk tableDestination 0 t).getLsbD i.val =
      (decide ((cutUV i).2.val / 4 = 0) && t.getLsbD ((cutUV i).2.val % 4)) := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
lemma destination_chunk_1 : ∀ (t : BitVec 4) (i : Fin 54),
    (chunk tableDestination 1 t).getLsbD i.val =
      (decide ((cutUV i).2.val / 4 = 1) && t.getLsbD ((cutUV i).2.val % 4)) := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
lemma destination_chunk_2 : ∀ (t : BitVec 4) (i : Fin 54),
    (chunk tableDestination 2 t).getLsbD i.val =
      (decide ((cutUV i).2.val / 4 = 2) && t.getLsbD ((cutUV i).2.val % 4)) := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
lemma destination_chunk_3 : ∀ (t : BitVec 4) (i : Fin 54),
    (chunk tableDestination 3 t).getLsbD i.val =
      (decide ((cutUV i).2.val / 4 = 3) && t.getLsbD ((cutUV i).2.val % 4)) := by decide +kernel

lemma expand_destination (x : V) (i : Fin 54) :
    (expand tableDestination x).getLsbD i.val = x.getLsbD (cutUV i).2.val := by
  simp only [expand,BitVec.getLsbD_or,destination_chunk_0,destination_chunk_1,destination_chunk_2,destination_chunk_3]
  generalize (cutUV i).2 = v
  fin_cases v <;> simp [nibble]

def cutCode (x : V) : BitVec 54 := expand tableSource x &&& ~~~(expand tableDestination x)

lemma cutCode_eq_semantic (x : V) : cutCode x = semanticCode x := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  let i : Fin 54 := ⟨k,hk⟩
  have spec := semanticCode_spec x i
  change (cutCode x).getLsbD i.val = (semanticCode x).getLsbD i.val
  simp only [cutCode, BitVec.getLsbD_and, BitVec.getLsbD_not, i.isLt,decide_true,
    Bool.true_and,expand_source,expand_destination]
  unfold Separates at spec
  cases h : x.getLsbD (cutUV i).1.val <;> cases h' : x.getLsbD (cutUV i).2.val <;> simp_all

lemma cutCode_spec (x : V) (i : Fin 54) :
    (cutCode x).getLsbD i.val = true ↔ Separates (cutUV i).1 (cutUV i).2 x := by
  rw [cutCode_eq_semantic]
  exact semanticCode_spec x i

end PEqualNP.Outside.L_clb_146.Residual

namespace PEqualNP.Outside.L_clb_146.Residual

lemma cut_goals : ∀ i : Fin 54, Separates (cutUV i).1 (cutUV i).2 a ∨
    Separates (cutUV i).1 (cutUV i).2 b := by unfold Separates; decide

def cuts (xs : List V) : BitVec 54 := xs.foldr (fun x s => cutCode x ||| s) 0

lemma cuts_bit (xs : List V) (i : Fin 54) : (cuts xs).getLsbD i.val = true ↔
    ∃ x ∈ xs, Separates (cutUV i).1 (cutUV i).2 x := by
  induction xs with
  | nil => simp [cuts]
  | cons x xs ih =>
    change (cutCode x ||| cuts xs).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, cutCode_spec, ih]
    simp only [List.mem_cons]
    grind

lemma cuts_full {k : ℕ} {xs : List V} (h : Live k xs.toFinset) : cuts xs = BitVec.allOnes 54 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have w := live_separates (cutUV ⟨i,hi⟩).1 (cutUV ⟨i,hi⟩).2 (cut_goals ⟨i,hi⟩) h
  simpa only [BitVec.getElem_allOnes, BitVec.getLsbD_eq_getElem hi]
    using (cuts_bit xs ⟨i,hi⟩).mpr (by simpa using w)

-- The live pool search adapts L_meta_6158.lean at the same pin for two outputs.
def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | x :: xs => (x, xs) :: (singles xs).map (fun (y, ys) => (y, x :: ys))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | x :: xs => (singles xs).map (fun (y, ys) => (x, y, ys)) ++
      (pairs xs).map (fun (y, z, ys) => (y, z, x :: ys))

lemma pick_one {α : Type} {x : α} {xs : List α} (hx : x ∈ xs) :
    ∃ r, (x, r) ∈ singles xs ∧ xs.Perm (x :: r) := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · exact ⟨ys, by simp [singles], .refl _⟩
    · obtain ⟨r, hm, hp⟩ := ih h
      exact ⟨y :: r, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(x,r), hm, rfl⟩),
        (hp.cons y).trans (.swap _ _ _)⟩

lemma pick_two {α : Type} {x y : α} {xs : List α} (hx : x ∈ xs) (hy : y ∈ xs) (hne : x ≠ y) :
    ∃ r, ((x,y,r) ∈ pairs xs ∨ (y,x,r) ∈ pairs xs) ∧ xs.Perm (x :: y :: r) := by
  induction xs with
  | nil => simp at hx
  | cons z zs ih =>
    rcases List.mem_cons.mp hx with h | hx
    · subst z
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hy).resolve_left hne.symm)
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(y,r), hm, rfl⟩)), hp.cons x⟩
    · rcases List.mem_cons.mp hy with h | hy
      · subst z
        obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hx).resolve_left hne)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(x,r), hm, rfl⟩)),
          (hp.cons y).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih hx hy
        refine ⟨z :: r, ?_,
          (hp.cons z).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons x))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(x,y,r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(y,x,r), hm, rfl⟩))

def keeps (x y : V) (r : List V) : List (List V) := [r, x :: r, y :: r, x :: y :: r]

lemma recover {xs r : List V} {x y : V} {s : Finset V}
    (hp : xs.Perm (x :: y :: r)) (hn : xs.Nodup) (hs : xs.toFinset = insert x (insert y s)) :
    ∃ t ∈ keeps x y r, t.Nodup ∧ t.toFinset = s := by
  have hnd := hp.nodup_iff.mp hn
  have hbase : xs.toFinset = insert x (insert y r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have hm : ∀ v, v ∈ r ↔ v ∈ s ∧ v ≠ x ∧ v ≠ y := by
    intro v
    have he : (v ∈ insert x (insert y r.toFinset)) ↔ (v ∈ insert x (insert y s)) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    grind
  by_cases hx : x ∈ s <;> by_cases hy : y ∈ s
  · refine ⟨x :: y :: r, by simp [keeps], hnd, ?_⟩
    ext v; simp [hm]; grind
  · refine ⟨x :: r, by simp [keeps], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [hm]; grind
  · refine ⟨y :: r, by simp [keeps], (List.nodup_cons.mp hnd).2, ?_⟩
    ext v; simp [hm]; grind
  · refine ⟨r, by simp [keeps], (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2, ?_⟩
    ext v; simp [hm]; grind

def terminal (xs : List V) : Bool := xs.contains a && xs.contains b

def leafGate (xs : List V) : Bool :=
  let test := fun (x,y,_) => ((x &&& y) == a || (x ||| y) == a) && xs.contains b ||
                            ((x &&& y) == b || (x ||| y) == b) && xs.contains a
  (pairs xs).any test

def branches (n : ℕ) (xs : List V) : List (List V) :=
  (pairs xs).flatMap fun (x, y, r) =>
    let d := cuts r
    [x &&& y, x ||| y].flatMap fun z =>
      if z == 0 || z == BitVec.allOnes 16 || xs.contains z then [] else
      let c := d ||| cutCode z
      let cx := cutCode x
      let cy := cutCode y
      let t := z :: r
      let ok := fun (l : ℕ) (mask : BitVec 54) => l ≤ n + 2 && mask == BitVec.allOnes 54
      (if ok t.length c then [t] else []) ++
      (if ok (t.length+1) (c ||| cx) then [z :: x :: r] else []) ++
      (if ok (t.length+1) (c ||| cy) then [z :: y :: r] else []) ++
      (if ok (t.length+2) (c ||| cx ||| cy) then [z :: x :: y :: r] else [])

lemma live_no_const {n : ℕ} {s : Finset V} (h : Live n s) :
    (0 : V) ∉ s ∧ BitVec.allOnes 16 ∉ s := by
  induction n generalizing s with
  | zero =>
    change s = goals at h
    subst s
    decide
  | succ n ih =>
    rcases h with h | ⟨x,y,z,r,_,ho,hz,rfl,ht⟩
    · exact ih h
    · have plain (u v w : V) (ho : operation u v w)
          (h : u = 0 ∨ u = BitVec.allOnes 16) : w = u ∨ w = v := by
        rcases h with rfl | rfl
        · rcases ho with rfl | rfl
          · left; simp
          · right; simp
        · rcases ho with rfl | rfl
          · exact .inr BitVec.allOnes_and
          · exact .inl BitVec.allOnes_or
      have hx : x ≠ 0 ∧ x ≠ BitVec.allOnes 16 := by
        constructor <;> intro h <;> apply hz
        · rcases plain x y z ho (.inl h) with rfl | rfl <;> simp
        · rcases plain x y z ho (.inr h) with rfl | rfl <;> simp
      have hy : y ≠ 0 ∧ y ≠ BitVec.allOnes 16 := by
        have hr : operation y x z := by
          simpa only [operation, BitVec.and_comm y x, BitVec.or_comm y x] using ho
        constructor <;> intro h <;> apply hz
        · rcases plain y x z hr (.inl h) with rfl | rfl <;> simp
        · rcases plain y x z hr (.inr h) with rfl | rfl <;> simp
      have hr := ih ht
      refine ⟨?_, ?_⟩
      · simp only [Finset.mem_insert, not_or] at *
        exact ⟨Ne.symm hx.1, Ne.symm hy.1, hr.1.2⟩
      · simp only [Finset.mem_insert, not_or] at *
        exact ⟨Ne.symm hx.2, Ne.symm hy.2, hr.2.2⟩

lemma operation_comm {x y z : V} (h : operation x y z) : operation y x z := by
  simpa only [operation, BitVec.and_comm y x, BitVec.or_comm y x] using h

lemma terminal_complete {xs : List V} (h : xs.toFinset = goals) : terminal xs = true := by
  simp only [terminal, Bool.and_eq_true, List.contains_iff_mem, ← List.mem_toFinset, h, goals]
  simp

lemma leaf_complete {xs : List V} (h : Live 1 xs.toFinset) : (terminal xs || leafGate xs) = true := by
  rcases live_first h with h | ⟨x,y,z,r,hxy,hz,hn,hs,ht⟩
  · simp [terminal_complete h]
  change insert z r = goals at ht
  have hmem : z = a ∨ z = b := by
    have : z ∈ goals := ht ▸ Finset.mem_insert_self z r
    simpa [goals] using this
  have hsub : r ⊆ xs.toFinset := by
    rw [hs]; intro v hv; simp [hv]
  have hpair (u v : V) (ho : operation u v z) {rem : List V} (hp : (u,v,rem) ∈ pairs xs) :
      leafGate xs = true := by
    have hab : a ≠ b := by decide
    have aux (q : V) (hq : q ∈ goals) (hn : q ≠ z) : q ∈ xs := by
      apply List.mem_toFinset.mp
      have hr : q ∈ insert z r := ht.symm ▸ hq
      exact hsub ((Finset.mem_insert.mp hr).resolve_left hn)
    apply List.any_eq_true.mpr
    refine ⟨(u,v,rem), hp, ?_⟩
    rcases hmem with rfl | rfl
    · have hb : b ∈ xs := aux b (by simp [goals]) hab.symm
      have ha : u &&& v = a ∨ u ||| v = a := ho.imp Eq.symm Eq.symm
      simp [leafGate, hb, ha, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem]
    · have ha : a ∈ xs := aux a (by simp [goals]) hab
      have hb : u &&& v = b ∨ u ||| v = b := ho.imp Eq.symm Eq.symm
      simp [leafGate, ha, hb, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem]
  obtain ⟨rem, hp, _⟩ := pick_two (List.mem_toFinset.mp (hs.symm ▸ Finset.mem_insert_self x _))
    (List.mem_toFinset.mp (hs.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self y r))) hxy
  rw [Bool.or_eq_true]
  exact .inr (hp.elim (hpair x y hz) (hpair y x (operation_comm hz)))

lemma branches_complete {k : ℕ} {xs : List V} (hn : xs.Nodup) (h : Live (k+1) xs.toFinset) :
    terminal xs = true ∨ ∃ t ∈ branches k xs, t.Nodup ∧ Live k t.toFinset := by
  rcases live_first h with h | ⟨x,y,z,s,hxy,ho,hz,hs,ht⟩
  · exact .inl (terminal_complete h)
  have hx : x ∈ xs := List.mem_toFinset.mp (hs.symm ▸ Finset.mem_insert_self x _)
  have hy : y ∈ xs := List.mem_toFinset.mp (hs.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self y s))
  obtain ⟨r, hp, hperm⟩ := pick_two hx hy hxy
  have hz' : z ∉ xs := fun h' => hz (List.mem_toFinset.mpr h')
  have hc := live_no_const ht
  have h0 : z ≠ 0 := fun e => hc.1 (e ▸ Finset.mem_insert_self z s)
  have h1 : z ≠ BitVec.allOnes 16 := fun e => hc.2 (e ▸ Finset.mem_insert_self z s)
  have hguard : (z == 0 || z == BitVec.allOnes 16 || xs.contains z) = false := by
    have hz0 : (z == 0) = false := beq_eq_false_iff_ne.mpr h0
    have hz1 : (z == BitVec.allOnes 16) = false := beq_eq_false_iff_ne.mpr h1
    simp only [hz0, hz1, Bool.false_or]
    cases h : xs.contains z
    · rfl
    · exact (hz' (List.contains_iff_mem.mp h)).elim
  have aux (u v : V) (hm : (u,v,r) ∈ pairs xs) (hh : operation u v z)
      (hs : xs.toFinset = insert u (insert v s)) (hp : xs.Perm (u :: v :: r)) :
      ∃ t ∈ branches k xs, t.Nodup ∧ Live k t.toFinset := by
    obtain ⟨t, hkeep, hnd, he⟩ := recover hp hn hs
    have hzt : z ∉ t := fun h' => hz (hs.symm ▸ Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (he ▸ List.mem_toFinset.mpr h')))
    have hnd' : (z :: t).Nodup := List.nodup_cons.mpr ⟨hzt,hnd⟩
    have ht' : Live k (z :: t).toFinset := by simpa [he] using ht
    have hlen := live_card ht'
    rw [List.toFinset_card_of_nodup hnd'] at hlen
    have hcuts := cuts_full ht'
    refine ⟨z :: t, ?_, hnd', ht'⟩
    simp only [branches, List.mem_flatMap]
    refine ⟨(u,v,r), hm, z, ?_, ?_⟩
    · simpa [operation] using hh
    simp only [hguard, Bool.false_eq_true, ↓reduceIte]
    simp only [keeps, List.mem_cons, List.not_mem_nil, or_false] at hkeep
    have inIf (l : ℕ) (c : BitVec 54) (w : List V) (hl : l ≤ k+2)
        (hc : c = BitVec.allOnes 54) :
        w ∈ (if (decide (l ≤ k+2) && c == BitVec.allOnes 54) then [w] else []) := by
      have h : (decide (l ≤ k+2) && c == BitVec.allOnes 54) = true :=
        Bool.and_eq_true_iff.mpr ⟨decide_eq_true hl, beq_iff_eq.mpr hc⟩
      rw [if_pos h]; exact List.mem_cons_self
    rcases hkeep with h | h | h | h <;> subst t <;>
      simp only [List.mem_append] <;> simp only [List.length_cons] at hlen
    · left; left; left
      apply inIf _ _ _ (by simpa only [List.length_cons] using hlen)
      change cutCode z ||| cuts r = _ at hcuts
      simpa only [BitVec.or_comm _ (cutCode z)] using hcuts
    · left; left; right
      apply inIf _ _ _ (by simpa only [List.length_cons] using hlen)
      change cutCode z ||| (cutCode u ||| cuts r) = _ at hcuts
      convert hcuts using 1 <;> ac_rfl
    · left; right
      apply inIf _ _ _ (by simpa only [List.length_cons] using hlen)
      change cutCode z ||| (cutCode v ||| cuts r) = _ at hcuts
      convert hcuts using 1 <;> ac_rfl
    · right
      apply inIf _ _ _ (by simpa only [List.length_cons, Nat.add_assoc] using hlen)
      change cutCode z ||| (cutCode u ||| (cutCode v ||| cuts r)) = _ at hcuts
      convert hcuts using 1 <;> ac_rfl
  refine .inr (hp.elim (fun h => aux x y h ho hs hperm) (fun h => aux y x h (operation_comm ho) ?_ ?_))
  · rwa [Finset.insert_comm]
  · exact hperm.trans (.swap _ _ _)


abbrev Cut := BitVec 54

def selected (p : Cut) (i : Fin 54) : Prop := p.getLsbD i.val = true

def Owned (s : Finset V) (x : V) (p : Cut) : Prop :=
  x ∈ s ∧ ∀ i, selected p i → ∀ y ∈ s,
    Separates (cutUV i).1 (cutUV i).2 y ↔ y = x

def Mixed (p : Cut) : Prop :=
  (∃ i : Fin 54, i.val < 30 ∧ selected p i) ∧
  (∃ i : Fin 54, 30 ≤ i.val ∧ selected p i)

def Clash (p q : Cut) : Prop :=
  ∃ i j, selected p i ∧ selected q j ∧
    ((cutUV i).1 = (cutUV j).2 ∨ (cutUV j).1 = (cutUV i).2)

lemma clash_symm {p q : Cut} (h : Clash p q) : Clash q p := by
  obtain ⟨i,j,hi,hj,he⟩ := h
  exact ⟨j,i,hj,hi,he.symm⟩

lemma clash_distinct {s : Finset V} {p q : Cut} {x y : V}
    (hp : Owned s x p) (hq : Owned s y q) (hc : Clash p q) : x ≠ y := by
  rintro rfl
  obtain ⟨i,j,hi,hj,hij⟩ := hc
  have h₁ := (hp.2 i hi x hp.1).mpr rfl
  have h₂ := (hq.2 j hj x hq.1).mpr rfl
  rcases hij with h | h
  · exact Bool.noConfusion (h₁.1.symm.trans (h ▸ h₂.2))
  · exact Bool.noConfusion (h₂.1.symm.trans (h ▸ h₁.2))

lemma half_a : ∀ i : Fin 54, 30 ≤ i.val → ¬ Separates (cutUV i).1 (cutUV i).2 a := by
  unfold Separates; decide
lemma half_b : ∀ i : Fin 54, i.val < 30 → ¬ Separates (cutUV i).1 (cutUV i).2 b := by
  unfold Separates; decide

lemma mixed_at_goals {p : Cut} {x : V} (ho : Owned goals x p) (hm : Mixed p) : False := by
  obtain ⟨⟨i,hi,hi'⟩,j,hj,hj'⟩ := hm
  have h : x = a ∨ x = b := by simpa [goals] using ho.1
  rcases h with rfl | rfl
  · exact half_a j hj ((ho.2 j hj' a ho.1).mpr rfl)
  · exact half_b i hi ((ho.2 i hi' b ho.1).mpr rfl)

lemma next_owner {k : ℕ} {x y z w : V} {r : Finset V} {p : Cut}
    (op : operation x y z) (ht : Live k (insert z r))
    (ho : Owned (insert x (insert y r)) w p)
    (keep : w ∉ ({x,y} : Finset V) ∩ r) : ∃ q, Owned (insert z r) q p := by
  have hsub : r ⊆ insert x (insert y r) := by intro q hq; simp [hq]
  have haz (i : Fin 54) (hi : selected p i) (hz : Separates (cutUV i).1 (cutUV i).2 z) :
      w ∈ ({x,y} : Finset V) := by
    rcases op_separates op hz with hz | hz
    · have he := (ho.2 i hi x (by simp)).mp hz
      simp [← he]
    · have he := (ho.2 i hi y (by simp)).mp hz
      simp [← he]
  by_cases hw : w ∈ r
  · refine ⟨w, by simp [hw], fun i hi q hq => ?_⟩
    have he : ¬ Separates (cutUV i).1 (cutUV i).2 z := fun hz =>
      keep (Finset.mem_inter.mpr ⟨haz i hi hz, hw⟩)
    rcases Finset.mem_insert.mp hq with eq | hq
    · rw [eq]
      constructor
      · exact fun h => (he h).elim
      · intro h
        exact (he ((ho.2 i hi z (h ▸ ho.1)).mpr h)).elim
    · exact ho.2 i hi q (hsub hq)
  · refine ⟨z, by simp, fun i hi q hq => ?_⟩
    have hs : Separates (cutUV i).1 (cutUV i).2 z := by
      obtain ⟨v,hv,hs⟩ := live_separates _ _ (cut_goals i) ht
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact hs
      · exact (hw (((ho.2 i hi v (hsub hv)).mp hs) ▸ hv)).elim
    rcases Finset.mem_insert.mp hq with rfl | hq
    · simp [hs]
    · constructor
      · intro hs'
        exact (hw (((ho.2 i hi q (hsub hq)).mp hs') ▸ hq)).elim
      · intro e
        exact e ▸ hs

lemma fanout_bound {n : ℕ} {s : Finset V} (h : Live n s) (f : Finset Cut)
    (hc : (↑f : Set Cut).Pairwise Clash)
    (hm : ∀ p ∈ f, Mixed p ∧ ∃ x, Owned s x p) : s.card + f.card ≤ n+2 := by
  classical
  induction n generalizing s f with
  | zero =>
    change s = goals at h
    subst s
    have he : f = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp => by
      obtain ⟨h₁,x,h₂⟩ := hm p hp
      exact mixed_at_goals h₂ h₁
    rw [he]
    decide
  | succ n ih =>
    rcases h with h | ⟨x,y,z,r,hxy,ho,hz,rfl,ht⟩
    · have := ih h f hc hm
      omega
    · let own : Cut → V := fun p => if hp : p ∈ f then (hm p hp).2.choose else 0
      have own_ok (p : Cut) (hp : p ∈ f) : Owned (insert x (insert y r)) (own p) p := by
        simpa only [own, dif_pos hp] using (hm p hp).2.choose_spec
      let keepers := ({x,y} : Finset V) ∩ r
      let pass := f.filter fun p => own p ∉ keepers
      let pay := f.filter fun p => own p ∈ keepers
      have hpay : pay.card ≤ keepers.card := by
        refine Finset.card_le_card_of_injOn own (fun p hp => (Finset.mem_filter.mp hp).2)
          (fun p hp q hq e => ?_)
        have hp' : p ∈ f := (Finset.mem_filter.mp hp).1
        have hq' : q ∈ f := (Finset.mem_filter.mp hq).1
        by_contra hn
        exact clash_distinct (own_ok p hp') (own_ok q hq') (hc hp' hq' hn) e
      have hparts : pay.card + pass.card = f.card := by
        exact Finset.card_filter_add_card_filter_not (s := f) (fun p => own p ∈ keepers)
      have hnext := ih ht pass
        (fun p hp q hq hn => hc (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 hn)
        (fun p hp => by
          obtain ⟨hp, hp'⟩ := Finset.mem_filter.mp hp
          exact ⟨(hm p hp).1, next_owner ho ht (own_ok p hp) hp'⟩)
      have hsize : (insert x (insert y r)).card + keepers.card = r.card+2 := by
        have h := Finset.card_union_add_card_inter ({x,y} : Finset V) r
        simpa [keepers, hxy, Nat.add_comm] using h
      have hzr : z ∉ r := fun h => hz (by simp [h])
      rw [Finset.card_insert_of_notMem hzr] at hnext
      omega

lemma nonzero_bit {m : ℕ} {x : BitVec m} (h : x ≠ 0) :
    ∃ i : Fin m, x.getLsbD i.val = true := by
  by_contra h'
  push_neg at h'
  apply h
  apply BitVec.eq_of_getElem_eq
  intro i hi
  change x[i] = (BitVec.ofNat m 0)[i]
  rw [BitVec.getElem_zero hi, ← BitVec.getLsbD_eq_getElem hi]
  simpa only [Bool.not_eq_true] using h' ⟨i,hi⟩

def low : Cut := 1073741823
def high : Cut := 18014397435740160

def mixedCheck (p : Cut) : Bool := (p &&& low) != 0 && (p &&& high) != 0

lemma low_bit : ∀ i : Fin 54, low.getLsbD i.val = decide (i.val < 30) := by decide
lemma high_bit : ∀ i : Fin 54, high.getLsbD i.val = decide (30 ≤ i.val) := by decide

lemma mixed_sound {p : Cut} (h : mixedCheck p = true) : Mixed p := by
  simp only [mixedCheck, Bool.and_eq_true, bne_iff_ne] at h
  obtain ⟨i,hi⟩ := nonzero_bit h.1
  obtain ⟨j,hj⟩ := nonzero_bit h.2
  simp only [BitVec.getLsbD_and, Bool.and_eq_true, low_bit, high_bit, decide_eq_true_eq] at hi hj
  exact ⟨⟨i,hi.2,hi.1⟩,j,hj.2,hj.1⟩

def srcMask (u : Fin 16) : Cut :=
  ([31,992,31744,0,1015808,32505856,273804165120,0,1040187392,70093866270720,17944029765304320,0,0,0,0,0] : List Cut).getD u.val 0

def dstMask (u : Fin 16) : Cut :=
  ([70644695826432,141289391652864,282578783305728,565157601248289,1130315133222912,2260630266445824,69273666,0,4521260532891648,138547332,277094664,0,9042521619972624,0,0,0] : List Cut).getD u.val 0

set_option maxRecDepth 8000 in
lemma src_mask_bit : ∀ (u : Fin 16) (i : Fin 54),
    (srcMask u).getLsbD i.val = decide ((cutUV i).1 = u) := by decide

set_option maxRecDepth 8000 in
lemma dst_mask_bit : ∀ (u : Fin 16) (i : Fin 54),
    (dstMask u).getLsbD i.val = decide ((cutUV i).2 = u) := by decide

def oneClash (p q : Cut) : Bool := (List.finRange 16).any fun u =>
  (p &&& srcMask u) != 0 && (q &&& dstMask u) != 0

def clashCheck (p q : Cut) : Bool := oneClash p q || oneClash q p

lemma one_clash_sound {p q : Cut} (h : oneClash p q = true) : Clash p q := by
  obtain ⟨u,_,hu⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, bne_iff_ne] at hu
  obtain ⟨i,hi⟩ := nonzero_bit hu.1
  obtain ⟨j,hj⟩ := nonzero_bit hu.2
  simp only [BitVec.getLsbD_and, Bool.and_eq_true, src_mask_bit, dst_mask_bit, decide_eq_true_eq] at hi hj
  exact ⟨i,j,hi.1,hj.1,.inl (hi.2.trans hj.2.symm)⟩

lemma clash_sound {p q : Cut} (h : clashCheck p q = true) : Clash p q :=
  (Bool.or_eq_true_iff.mp h).elim one_clash_sound (fun h => clash_symm (one_clash_sound h))

def suffixes {α : Type} : List α → List (α × List α)
  | [] => []
  | x :: xs => (x,xs) :: suffixes xs

lemma suffix_mem {α : Type} {x : α} {xs r : List α} (h : (x,r) ∈ suffixes xs) :
    x ∈ xs ∧ r ⊆ xs := by
  induction xs with
  | nil => simp [suffixes] at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with h | h
    · cases h
      exact ⟨by simp, fun z hz => List.mem_cons_of_mem _ hz⟩
    · have hh := ih h
      exact ⟨List.mem_cons_of_mem _ hh.1, fun z hz => List.mem_cons_of_mem _ (hh.2 hz)⟩

def hasClique : ℕ → List Cut → Bool
  | 0, _ => true
  | n+1, ps => (n+1 ≤ ps.length) && (suffixes ps).any (fun (p,r) =>
      hasClique n (r.filter (clashCheck p)))

lemma has_clique_sound {n : ℕ} {ps : List Cut} (h : hasClique n ps = true)
    (hself : ∀ p ∈ ps, ¬ Clash p p) :
    ∃ f : Finset Cut, f.card = n ∧ (↑f : Set Cut).Pairwise Clash ∧ ∀ p ∈ f, p ∈ ps := by
  induction n generalizing ps with
  | zero => exact ⟨∅, rfl, by simp, by simp⟩
  | succ n ih =>
    simp only [hasClique, Bool.and_eq_true] at h
    obtain ⟨⟨p,r⟩,hr,hc⟩ := List.any_eq_true.mp h.2
    obtain ⟨hp,hsub⟩ := suffix_mem hr
    have hfit (q : Cut) (hq : q ∈ List.filter (clashCheck p) r) : q ∈ ps ∧ Clash p q :=
      ⟨hsub (List.mem_filter.mp hq).1, clash_sound (List.mem_filter.mp hq).2⟩
    obtain ⟨f,hn,hf,hs⟩ := ih hc (fun q hq => hself q (hfit q hq).1)
    have hpf : p ∉ f := fun h' => hself p hp (hfit p (hs p h')).2
    refine ⟨insert p f, by simp [Finset.card_insert_of_notMem hpf, hn], ?_, ?_⟩
    · intro u hu v hv hne
      rcases Finset.mem_insert.mp hu with eq | hU
      · subst u
        exact (hfit _ (hs _ ((Finset.mem_insert.mp hv).resolve_left hne.symm))).2
      · rcases Finset.mem_insert.mp hv with eq | hV
        · subst v
          exact clash_symm (hfit _ (hs _ hU)).2
        · exact hf hU hV hne
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hp
      · exact (hfit _ (hs _ hu)).1

lemma single_perm {α : Type} {xs r : List α} {x : α} (h : (x,r) ∈ singles xs) :
    xs.Perm (x :: r) := by
  induction xs generalizing r with
  | nil => simp [singles] at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with he | h
    · cases he
      rfl
    · obtain ⟨⟨z,t⟩,ht,he⟩ := List.mem_map.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      exact ((ih ht).cons y).trans (.swap _ _ _)

def uniquePool (xs : List V) : List Cut :=
  ((singles xs).map fun (x,r) => cutCode x &&& ~~~cuts r).filter mixedCheck

lemma unique_pool_sound {xs : List V} {p : Cut} (hp : p ∈ uniquePool xs) :
    Mixed p ∧ ∃ x, Owned xs.toFinset x p := by
  obtain ⟨hm,hc⟩ := List.mem_filter.mp hp
  obtain ⟨⟨x,r⟩,hr,rfl⟩ := List.mem_map.mp hm
  have hperm := single_perm hr
  refine ⟨mixed_sound hc, x, List.mem_toFinset.mpr (hperm.mem_iff.mpr (by simp)), ?_⟩
  intro i hi y hy
  have bit : (cutCode x).getLsbD i.val = true ∧ (cuts r).getLsbD i.val = false := by
    simpa [selected, i.isLt] using hi
  have hsep := (cutCode_spec x i).mp bit.1
  constructor
  · intro h
    rcases List.mem_cons.mp (hperm.mem_iff.mp (List.mem_toFinset.mp hy)) with h' | h'
    · exact h'
    · exact Bool.noConfusion (bit.2.symm.trans ((cuts_bit r i).mpr ⟨y,h',h⟩))
  · rintro rfl
    exact hsep

def tooFew (n : ℕ) (xs : List V) : Bool :=
  (n+2 < xs.length) || hasClique (n+2-xs.length+1) (uniquePool xs)

lemma too_few_sound {n : ℕ} {xs : List V} (nd : xs.Nodup) (h : tooFew n xs = true) :
    ¬ Live n xs.toFinset := by
  intro hl
  have hsize := live_card hl
  rw [List.toFinset_card_of_nodup nd] at hsize
  rcases Bool.or_eq_true_iff.mp h with h | h
  · have : n + 2 < xs.length := of_decide_eq_true h
    omega
  · have hs (p : Cut) (hp : p ∈ uniquePool xs) : ¬ Clash p p := by
      obtain ⟨_,x,hx⟩ := unique_pool_sound hp
      exact fun hc => clash_distinct hx hx hc rfl
    obtain ⟨f,hc,hp,hmem⟩ := has_clique_sound h hs
    have hb := fanout_bound hl f hp (fun p h => unique_pool_sound (hmem p h))
    rw [List.toFinset_card_of_nodup nd, hc] at hb
    omega


def transpose (x : V) : V := (x &&& 33825) ||| ((x &&& 2114) <<< 3) ||| ((x &&& 132) <<< 6) ||| ((x &&& 8) <<< 9) ||| ((x &&& 16912) >>> 3) ||| ((x &&& 8448) >>> 6) ||| ((x &&& 4096) >>> 9)
def transposeIdx (i : Fin 16) : Fin 16 := ([0,4,8,12,1,5,9,13,2,6,10,14,3,7,11,15] : List (Fin 16)).getD i.val 0

lemma transpose_bit (x : V) (i : Fin 16) : (transpose x).getLsbD i.val = x.getLsbD (transposeIdx i).val := by
  fin_cases i <;> simp [transpose,transposeIdx,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft]

def Ren (f : V → V) : Prop :=
  Function.Injective f ∧ f a = a ∧ f b = b ∧
  (∀ x y, f (x &&& y) = f x &&& f y) ∧ (∀ x y, f (x ||| y) = f x ||| f y)

lemma ren_from_idx (f : V → V) (g : Fin 16 → Fin 16) (h : Function.Surjective g)
    (hb : ∀ x i, (f x).getLsbD i.val = x.getLsbD (g i).val)
    (ha : f a = a) (hc : f b = b) : Ren f := by
  refine ⟨?_,ha,hc,?_,?_⟩
  · intro x y he
    apply BitVec.eq_of_getElem_eq
    intro i hi
    obtain ⟨j,hj⟩ := h ⟨i,hi⟩
    have e := congrArg (fun w : V => w.getLsbD j.val) he
    simpa only [hb, hj, BitVec.getLsbD_eq_getElem hi] using e
  · intro x y
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simpa only [← BitVec.getLsbD_eq_getElem hi, hb _ ⟨i,hi⟩, BitVec.getLsbD_and]
  · intro x y
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simpa only [← BitVec.getLsbD_eq_getElem hi, hb _ ⟨i,hi⟩, BitVec.getLsbD_or]


def allRen : List (V → V) := [id,transpose]

lemma valid_all_ren (f : V → V) (h : f ∈ allRen) : Ren f := by
  simp only [allRen,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · exact ⟨fun _ _ h => h,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  · exact ren_from_idx _ _ (by unfold Function.Surjective; decide) transpose_bit (by decide) (by decide)

lemma live_rename {f : V → V} (hf : Ren f) {k : ℕ} {s : Finset V} (h : Live k s) :
    Live k (s.image f) := by
  induction k generalizing s with
  | zero =>
    change s = goals at h
    subst s
    change goals.image f = goals
    simp [goals, hf.2.1, hf.2.2.1]
  | succ k ih =>
    rcases h with h | ⟨x,y,z,r,hxy,ho,hz,rfl,ht⟩
    · exact .inl (ih h)
    · refine .inr ⟨f x,f y,f z,r.image f,fun eq => hxy (hf.1 eq),?_,?_,by simp,?_⟩
      · rcases ho with rfl | rfl
        · exact .inl (hf.2.2.2.1 _ _)
        · exact .inr (hf.2.2.2.2 _ _)
      · intro bad
        obtain ⟨u,hu,e⟩ := Finset.mem_image.mp bad
        exact hz (hf.1 e ▸ hu)
      · simpa only [Finset.image_insert] using ih ht

def encodeWords : List V → ℕ
  | [] => 0
  | x :: xs => (encodeWords xs + 1) * 65536 + x.toNat

lemma encodeWords_injective : Function.Injective encodeWords := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => rfl
    | cons y ys => simp only [encodeWords] at h; omega
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => simp only [encodeWords] at h; omega
    | cons y ys =>
      simp only [encodeWords] at h
      have hx : x.toNat < 65536 := x.isLt
      have hy : y.toNat < 65536 := y.isLt
      have eq : x = y := BitVec.eq_of_toNat_eq (by omega)
      have tail := ih (show encodeWords xs = encodeWords ys by omega)
      rw [eq,tail]

def insertWord (x : V) : List V → List V
  | [] => [x]
  | y :: ys => if x.toNat ≤ y.toNat then x :: y :: ys else y :: insertWord x ys

lemma mem_insertWord (w x : V) (xs : List V) : w ∈ insertWord x xs ↔ w = x ∨ w ∈ xs := by
  induction xs with
  | nil => simp [insertWord]
  | cons y ys ih =>
    simp only [insertWord]
    split <;> simp [ih,or_assoc,or_comm,or_left_comm]

def sortedWords : List V → List V
  | [] => []
  | x :: xs => insertWord x (sortedWords xs)

lemma mem_sortedWords (w : V) (xs : List V) : w ∈ sortedWords xs ↔ w ∈ xs := by
  induction xs with
  | nil => simp [sortedWords]
  | cons x xs ih => simp [sortedWords,mem_insertWord,ih]

def pack (xs : List V) : ℕ := encodeWords (sortedWords xs)

lemma pack_eq {xs ys : List V} (h : pack xs = pack ys) : xs.toFinset = ys.toFinset := by
  have eq := encodeWords_injective h
  ext x
  simp only [List.mem_toFinset,←mem_sortedWords x xs,←mem_sortedWords x ys]
  rw [eq]

def index (xs : List (List V)) : Std.TreeSet ℕ :=
  match xs with
  | [] => ∅
  | x :: r => (index r).insert (pack x)

lemma indexed {xs : List (List V)} {key : ℕ} (h : key ∈ index xs) :
    ∃ t ∈ xs, pack t = key := by
  induction xs with
  | nil => exact (Std.TreeSet.not_mem_emptyc h).elim
  | cons t r ih =>
    rw [index, Std.TreeSet.mem_insert] at h
    rcases h with h | h
    · exact ⟨t, by simp, by simpa using h⟩
    · obtain ⟨u,hu,hkey⟩ := ih h
      exact ⟨u, by simp [hu], hkey⟩

def hits (t : Std.TreeSet ℕ) (xs : List V) : Bool :=
  allRen.any fun f => t.contains (pack (xs.map f))

lemma hit_sound {n : ℕ} {xs : List V} {tbl : List (List V)}
    (hh : hits (index tbl) xs = true) (h : Live n xs.toFinset) :
    ∃ t ∈ tbl, Live n t.toFinset := by
  obtain ⟨f,hf,ht⟩ := List.any_eq_true.mp hh
  obtain ⟨t,hm,hk⟩ := indexed (Std.TreeSet.contains_iff_mem.mp ht)
  have he := pack_eq hk
  have hl := live_rename (valid_all_ren f hf) h
  have hmap : (xs.map f).toFinset = xs.toFinset.image f := by ext x; simp
  exact ⟨t,hm,by rw [he,hmap]; exact hl⟩

def rejects (k : ℕ) (t : Std.TreeSet ℕ) (xs : List V) : Bool :=
  tooFew k xs ||
    match k with
    | 0 => !terminal xs
    | 1 => !(terminal xs || leafGate xs)
    | _+2 => hits t xs

def stable (n : ℕ) (prev states : List (List V)) : Bool :=
  let t := index prev
  states.all fun xs => decide xs.Nodup &&
    match n with
    | 0 => !terminal xs
    | 1 => !(terminal xs || leafGate xs)
    | k+2 => !terminal xs && (branches (k+1) xs).all (rejects (k+1) t)

lemma reject_sound {k : ℕ} {prev : List (List V)} {xs : List V}
    (nd : xs.Nodup) (h : rejects k (index prev) xs = true)
    (hs : ∀ t ∈ prev, ¬ Live k t.toFinset) : ¬ Live k xs.toFinset := by
  intro hl
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact too_few_sound nd h hl
  · cases k with
    | zero =>
      change xs.toFinset = goals at hl
      have hn : (!terminal xs) = true := h
      rw [terminal_complete hl] at hn
      contradiction
    | succ k =>
      cases k with
      | zero =>
        have h' : (!(terminal xs || leafGate xs)) = true := h
        rw [leaf_complete hl] at h'
        contradiction
      | succ k =>
        obtain ⟨t,ht,hl⟩ := hit_sound h hl
        exact hs t ht hl

lemma stable_sound {n : ℕ} {prev states : List (List V)}
    (h : stable n prev states = true)
    (hp : ∀ t ∈ prev, ¬ Live (n-1) t.toFinset) : ∀ t ∈ states, ¬ Live n t.toFinset := by
  intro xs hxs hl
  have h' := List.all_eq_true.mp h _ hxs
  obtain ⟨nd, hnext⟩ := Bool.and_eq_true_iff.mp h'
  have nd' : xs.Nodup := of_decide_eq_true nd
  cases n with
  | zero =>
    change xs.toFinset = goals at hl
    have hn : (!terminal xs) = true := hnext
    rw [terminal_complete hl] at hn
    contradiction
  | succ n =>
    cases n with
    | zero =>
      have hn : (!(terminal xs || leafGate xs)) = true := hnext
      rw [leaf_complete hl] at hn
      contradiction
    | succ k =>
      obtain ⟨hterm, hon⟩ := Bool.and_eq_true_iff.mp hnext
      rcases branches_complete nd' hl with hterm' | ⟨t, ht, hn, hl⟩
      · rw [hterm'] at hterm
        contradiction
      · exact reject_sound hn (List.all_eq_true.mp hon t ht) hp hl

end PEqualNP.Outside.L_clb_146.Residual

namespace PEqualNP.Outside.L_clb_146.Residual

def layer0 : Array Nat := #[]

def layer1 : Array Nat := #[]

def layer2 : Array Nat := #[0x8abb032081998007c4cd0190415d4003e22680eea0c82001f113207770641000f888c039803208038444601c8c190401fe222c0e460c8200ff0701044502730137]

def layer3 : Array Nat := #[0x888903bb832080108007c44481dd41904008c003e22240e600c8200e2000d1112072706410071000f88890391832080400003444481c8c19040200001222240e460c8200ee001f1112072306410075000f88890391832080388003c1c04111409cc04d000120e02088a04e60262000f0701044502730116002283808222813980828019c1c041114089c05c404de0e02088a044e027000e107010445022301380070,0x889903a0833b83208007c44c81c0419dc1904003e22400ee20e8a0cce006711180771073006470070888c03a0839803338038444601d041c8c199c01fe22300e820c82046000e111180730060100710040888c0391832080388007c44601c8c18040200010222300e020c82046000e11116077307230645007f888b03b883918322803fc44581d041c8c199c01fe222c0e460c8200e2001f11160723060100800040,0x889903bb83a083338007c44c81ddc18041104003e22640eee0c020082001f1132077704410201000f889903bb820081208007c44c81dd41904088c003e22640ee60e8a0cee005f1132077307450677000f889903b9832283208007c44c81dcc19041114003e22640ee20cce0c82001f1132077106470641000f889903b3832080388007c44c81d44199c1904003e22640e8a0ce60c82001f1132074506410273000f,0x899a02ba822081008007c45c8191419040ccc003e22e40c82088a0666001f1134077507710645000f889a03ba822081008007c44d01dcc1d1419dc003e22680ee20e8a0cee001f1134077106450641000f889a03b8832082228007c44c81ddc1dcc1914003e22640eee0ee20c8e001f1132077707710645000f889903bb83a883338007c44c81ddc1d1419cc003e22640eee0e8a0cc2001f1132077707410677000f,0x899a03b8832282ba8007c4cd01d0419dc15d4003e26680e820cce0aea001f1334066706410171000f899a033383208088003844cd01914190405c4003e26680c8a0c82024000e113340645064101100070899a032082b882228007c4cd01904155401c4003e26680c820a8a00e2001f1334064104450171000f899a032082228090003844cd019041114044001c226680c020aea0082001f13340601047501100040,0x45de01c04111409cc04fe2eac0c820446024000e11576133407710641000f8abb03b8832281998007c55d81d44199c0ccc003e2aec088206660402001f1556133406410571000f8aab0320819980388007c55581904088c048001c226700e02088a04e602ff1334117207750641000f]

def layer4 : Array Nat := #[0x889903a28339813980078000444c81d1419c4199c003c000222640e820e020cee001e00011132074106770667000f0000888c03a08333811800380000444601cc01c04191c01c0000222300e600c02088a00e00001111607230645008000700000888b038082228139801b800041c04111409cc04d0003c0000000222680ee20c8a001e00000001113207730645000f00000000889903b88323800780000000444c81d44199c003c0000000222640e8a0ce6001e00000001113207410677000f,0x899a03a08333808800380000445c81dc419140ccc003c000222700e020cce08a000e000011138070104450273007f0000889a03b883a2833380078000444d01dc419141114003c000222640ee60ee20c8a001e00011132077307450677000f0000889903b983a2833380078000444c81dcc19141114003c000222640ee20e8a0cee001e00011132077107450667002f0000889903b883a2833380078000444c81dc41d14198c003c000222640ee20e820cce001e00011132077106670645000f,0x838083338222809a00388007c1c04111409cc0448008c00120e02088a04e602020068000907010445022301710134000483808222811180b880988003c1c041114088c04d001c400120e02088a0446026200e2000f070104450223011600710022838082228111808280388019800045cd045c81dcc1914003c00022e6822e40ee20c8a001e00011576133407710645000f0000899a03b8832280b88007800044cd01dc41914048001c0000226680ee20c8a022000e000011334074106670171000f,0x888903808320831380388007c44481c04190408c001c4001a22240e020c82044e00e2001f111207010641022300800006888903808320811180400002444481c041904088c01c4001e22240cce0c82064600e2001f11120645064103330071000f888903228320819180388007c444819041554088c01c4003e22240c820a8a044600e2001f11120641044503330071000f888903208222819180388007c4448180415d4088c0104003e22240c0208ea06460082001f07010667044501710134000f,0x888903918322832080400007c44481c8c1914190401c4003e22240e460c8208ea00e2001f11120723064104450080000f888903918320822280388007c44481c8c190401c40040001a22240e460c8200e200200009111207230601008000410006888903918300804000208002444481c8c180401dc0104003e22240e460c0200ea0082001f111207230601007100410007888903918220810080400002444481c84199c190401c4003e22240e200c820c4e00e2001f111207100641022300710006,0x888903a08391833380388003c44481d041914188c01c4003e22240e820c82046000e2000d11120741064102270071000f888903a08320811180400003444481d041904088c0200001222240e820c82044600e2000f11120730066706410071000f888903980323832080388007c44481cc0180401c40104001a22240e4e0c0200e20082001f11120723067706410071000f88890391833a832080388007c44481c8c199c19040200003e22240e460cce0c8200e2001f11120723064706410071000f,0x888903b38320803880108007c44481d941904088c01c4003e22240ea00c82044600e2000d11120747064102230071000f888903a28391832080388007c44481d1419cc19040084003e22240e8a0c820c460100001f11120745064106230071000f888903a28320813980108007c44481d141904088c01c4003e22240e820e600cce00e2000d11120741072706670071000f888903a08391833380400003444481d041c8c199c0200001222240e820e460cce00ee001f11120741072306670075000f,0x888903b883a2833b80118007c44481dc41d14199c00d0003e22240ee20e600c8e00e2000d11120771072706450071000f888903b88391832280400002444481dc41c8c191401d4003e22240ee20cce0c820042001f11120771064706410021000f888903b88322832080118007c44481dc419041114008c003e22240ee20c82044e00e2001f111207710641022300800004888903b38391832080388007c44481d9c1904188c01c4003e22240ece0c82046000e2001f11120767064102230071000f,0x888903bb8320811180388007c44481ddc180411040084003e22240eee0c0200820042001f11120777040102410021000f888903ba83b8832280118007c44481dd41c8c190401c4003e22240eea0c820c4600e2001f11120775044102010023000f888903b983a2833b80180007c44481dcc1d1419dc008c003e22240ee60e8a0cee0042001f11120773072706450071000f888903b98391832280400002444481dcc1c8c191401d4003e22240ee60c8a0c820042001f11120773064104450021000f,0x888b03918380832280400038444581c8c1c04111409cc01fe222c0e460e02088a04e200ff11160723070104450263007f888b03918300822280400038444581c8c180401c40104003e222c0e460882040200e2001f11160701064102230071000f888b03808300811180400020444481ddc1dcc19140084003e22240eee0ee20c8e0042001f11120777077106450021000f888903bb83a2833980108007c44481ddc1d1419840084003e22240eee0e460c8200e2001f11120777064106230071000f,0x888c03918300822280400038444601c8c180401c40104003e22300e200c02044600e2008111180701064102230071000f888c03808300811800388020444601c041804088c02000102222c0f000e02088a04e6004511160773072306450071000f888b03b98380822281398017c44581dc41c8c191401c4003e222c0ee20e02088a0446006f11160771064102230071000f888b03a08391833380388007c44581d041904088c01c4003e222c0e4e0e02088a04e600ff111607230701066700800040,0x889003b88380833382228019c44801d181c9011d4088c01c222400e8a0e4808ea044800e1112007450701066700710033889003a28380822281398019c44801ca01c04111409cc01c222400e460e02088a04e600eb111807710745066702300070888c03b88300822281180038444601d041c8c199c01c4003e22300e820e020cce046000e111180741064102230071000f888c03980380833380388020444601cc01c04111409cc01c222300e460e020cce0100008111180723070104450273007f,0x889903b38300803880208007c44c81d141c8c19dc09cc003e22640e8a0e460cee00e2001f11320745072304750273000f889903a28390833b81398007c44c81d141c0419dc09cc003e22640e8a080204e60482001f11320741070106770667000f889903a08333832080388007c44c81c0419dc18040104003e22640e020cee0a8a04e6001f11320701067704450373000f889903808333832080388007c44801dc81d18199c088c01c222400ee20e8a0cd0044800e1112007710745066702240070,0x889903b98382822281398007c44c81dcc1c0419dc111400be22640ee60e020cee088a001f11320773070104450277000f889903b98222822081008007c44c81dc41d1419dc199c003e22640ee20e8a0cee04e6001f11320771074506770223000f889903b883a2833383308007c44c81dc41d14199c09cc003e22640ee20cce0c020882001f11320771066706010041000f889903b88333822081008007c44c81dc419141904088c003e22640ee20c82088a0446001f11320767074106670071000f,0x889903ba8220811181008007c44c81dcc1dc41d14199c003e22640ee60ee20c8a088a001f11320773074507010677000f889903b983a2833b82228007c44c81dcc1d1419dc09cc003e22640ee60e8a0cee0446001f11320773074506770071000f889903b983a2833b80108007c44c81dcc1d14199c09cc003e22640ee60e8a0cce00e2001f11320773074504750273000f889903b983a2823a81118007c44c81dcc1d14119409cc003e22640ee60e8a088a04e6005f11320773074504450273000f,0x889903bb83b883a283338007c44c81ddc1dc418041114003e22640eee0ee2088a0402001f11320777074504010273000f889903bb8380833b80208007c44c81ddc1c04199c1104003e22640eee0e020cce0082001f11320777070106610445000f889903bb8380822281398017c44c81ddc1c04111409cc003e22640eee0e02088a0482001f11320777070104410273000f889903bb8380822081118007c44c81ddc1804111409cc003e22640eee0c02088a00e2001f11320775077106450223000f,0x889a03ba83b8822281008007c44d01dd41c04111409cc003e22680eea0e0208820446001f11340773074504450273000f889a03b98380833b82228007c44d01dc41d14199c0200003e22680ee20e8a0cce00e2001f11340771074504750223000f889a03b883a2822281400007c44d01dc41d14111409cc003e22680ee20e020cee088a001f11340771044504410201000f889a03a28380833b81398007c44d01d141c0419dc01c4003e22680e8a0e0208ea04e6001f11320777077304450201000f,0x899a0300822280b880208007c4cd018041114050401c4003e26680c02088a022000e2008113340575057104450201000f899a02b88222822081008007c4cd015541104080401c4003e26680a8a0882040200e2001f13340445044102010171000f88b903b883a2833381998007c45c81dc4191411140ccc003e22e4088a088206660402001f113807800701044502270070889c03b8838082228113803fc44d81dcc1c04111409cc003e22680f000e02088a04e6000911340777070104450273000f,0x899a038082ba822081118007c4cd01c041514111409cc00fe26680e020a0c088a04e600ff133407010445027301800004899a03808222813980ba8007c4cd01c04111409cc05c4001e26680e02088a04e6022000e9133407010445027301080070899a0380822281398082803fc4cd0199c180405c40104003e26680cce0c02022000e2008113340601057505450071000f899a030082ba822280b88007c4cd0180415d4111401c4003e26680c020a8a00e20082001f133406010475044501100070,0x899a03a08333822280b88007c4cd01d04199c1114044001c226680e820aea08ea0446001f13340741057504450223000f899a0380833b82ba80208007c4cd01c0419dc11d40440010226680e020cce0aea0082001f133407010667047501100040899a03808333822280a0003844cd01c04191415d405c4003e26680e020c8a0aea00e2001f133407010645047501100070899a038082bb022281398007c4cd01c0415d4111409cc003e26680e020aea088a04e2001f13340701057504450263000f,0x899a08b903b8832283208007c4cd045c81dc419041114003e266822400ee20e8a0cce00ff13341112077506410071000f899a088903b3832080388007c4cd044481d14190401c4003e26680ee20e8a0cce02e2001f133407710745066701200070899a03b883a283338088003844cd01dc41914155401c4003e26680ee20c8a0a8a00e2001f13340771064504450171000f899a03b8832282228090003844cd01dc419141114044001c226680ee20aea088a0402001f13340741066705450071000f,0x8aab099a02b8822081008007c555844481c8c190401c4003e2aac0ee20c8a066600e2001f1556077106450223012000708aab03a88333819980388007c55581d44199c088c048001c22aac08820666040200e2001f13380701044502730171000f899c0380822281398088003844ce01c041114089c060005c226700e02088a044e030000e1133807010445022301800070899a08b903ba83b883228007c4cd045c81dd411040804003e266822e40ee60e8a0cee001f13341172077107450677000f,0x8bab03b8832281118090003845cd045c81dcc1d14199c003e2e6822e40ee60c8a088a001f17341172077107450667000f8b9a08b903b8832282228007c5cd044481d14190401c4003e2aec26680ee20e8a0cee001f15761334077104410201000f8abb03b88222819981008007c55d81d4411140ccc088c003e2aec0e02088a066604e6001f15760701044103330223000f8aab099a03b8832080388007c55584cd01d44190401c4003e2aac26680e820c8200e2001f15561334070106410071000f,0x117781112072306410071000f8bbc03808222813980988007c5de01c041114088c050001c22eac2e6822e40ee20cce001f17561112072306410071000f]

def layer5 : Array Nat := #[0x88990380833b8020800780000000444c81c0419cc1114003c0000000222640e020cce00a2001e000000011132070106470071000f000000008899038083228139800780000000444801d081114088c01c00000000222400e82088c044600e00000000111200741044502240070000000008890038083228112003800000000444801c04111409cc00cc00000002222c0e460c8a00e2001e000000011116070104450273002f00000000888903b983228010800780000000444481dc4191c0084003c0000000222240ee20c8a0046001e000000011112074506730021000f,0x88a0038082228112003800000000444d81c04111409cc003c0000000222680ee2088a0402001e000000011134070106450071000f00000000889903b982228100800780000000444c81dc41d14199c003c0000000222640ee20c8a0446001e000000011132077104450203000f00000000889903a882228111800780000000444c81d14188c01c4003c0000000222640e8a08e20446001e000000011132074504010273000f00000000889903a083338038800780000000444c81d0411d4088c003c0000000222640e82088a04e6001e000000011132072306450071000f,0x888903808222813980188003800041dc41c041114088c04c8003c00020e02088a044602e40264001e000107010445022301710134000f0000838082228111809a00388007800041c041114088c04c801c4003c00020e02088a0446022c010000e0000000011334117207710645000f00000000899a0380832280b880078000000044cd01c041914044001c00000000226680c020a8a00e2001e000000011334060104450171000f00000000899a03008222808800380000000044cd015c411140804003c0000000222e40e02088a04e6007e0000000111400702044502230070,0x888903a083338111804000020000444481d04199c088c01c4001c000222240e600e020c8e00e2000c000111120730060104450071000600008889039383918322803880078000444481c9c1c04191401c4003c000222240e4e0c02088a00e2001e000111120723067106450071000f00008889039183338320803880078000444481c8c1914190401c4003c000222240e460c8a010000e20008000111120723064500750071000f00008889039183208222803880078000444481c8c1804111401c4001c000222240e020c8a044600e2000e0001111207010445027300340004,0x888903a283208311803880078000444481d141904088c01c4003c000222240e8a0c4608e204e6001e000111120741073006670071000f0000888903a08391833b803880078000444481d041c8c199c0200003c000222240e820e460cce00e2001e000111120741072306450071000f0000888903a083908333803880078000444481d0419dc11d408c0003c000222240e820cce0c4600e2001e000111120741066704750230000f0000888903a083338191803880078000444481d04199c08c001c40018000222240e820cce044e00e2001e0001111207410667022300800006,0x888903b383208111803880078000444481d8c1c8c191401c4003c000222240ea20e460cce00e2001e000111120745072306730071000f0000888903a283918338803880078000444481d141c8c198c01c4003c000222240e8a0e460cc200e2001e000111120745072306270071000f0000888903a283398311804000078000444481d1419cc188c01c4003c000222240e8a0ce604e60042001e000111120745067302230071000f0000888903a283388311803880078000444481d14198c188c01c4003c000222240e8a0cc6044600e2001e000111120745066102230071000f,0x888903b983228222801080078000444481dc41d14199c00c0003c000222240ee20e8a0cce0046001e000111120771074506670021000f0000888903b883a28331801080078000444481dc41cc0191c01c4003c000222240ee20e460c8e00e2001e000111120771072306450080000f0000888903b883918322803880078000444481dc4199c19140084003c000222240ee20c8a0c4600e2001e000111120771064504450023000f0000888903b883228199803880078000444481dc419140c8c01c4003c000222240ee20c8a044e00e2001e0001111207710645022300800004,0x888b039183808322803880078000444581c8c1c04111409cc01fc0002222c0e460c8a044600e2001e000111160723060104450071000f0000888b038083338111804000200000444581c041914088c020001c00002222c0e020c8a044600e2001e000111160701044502730227007f0000888b038082228139811180178000444581c04111409cc020000880002222c0e02088a044600e2006e000111120773077106450021000f0000888903b983a2833b801080078000444481dcc1d14199c0084003c000222240ee60e460c8a0100001e000111120773072306450071000f,0x888c03a083338111803880078000444601cc01c04199c111401c0000222300e600e02088a046000e0000111180723060104450071000f0000888c038083338228003880100000444601c04199c111401c400bc000222300e020cce046000e2008000011118070106670223008000400000888c038083228111803880078000444601c041804111408c001c0000222300e02088a04e6046000e0000111180701044502230071002f0000888b03b8838082228113803f8000444581dc41c041114088c00bc0002222c0ee20c8a044600e2001e000111160741066702230071000f,0x8890039183808222813a00388000444801c8c1c04111409d001c0000222400e460e02088a04e600e2000111200702064504450223007000008890038083338222819200380000444801c04199c111401c400cc000222400e020c8c088a044600e0000111200701064504450224007000008890038083228111803880028000444801c0415d81114088c01c0000222400e02088a064804e600e000011120070104450273022800700000889003808222811180b900200000444801c041114088c050801c0000222300ee20e02088a046000e00001111807450701066702300070,0x889003a28380823a811200380000444801d081d041114088c01c0000222400e840e04088a044600e000011120074107020445022300700000889003a083808222811200380000444801ca01c04111408a001c0000222400e480e040cce088a00e0000111200724070204450273007000008890039203808334022280380000444801c901c04199c111401c0000222400e480e02088a04e800e0000111200724070104450273007000008890039183810222813980380000444801c8c1c0419a0111801c0000222400e460e020cce088a00e20001112007230701044602730070,0x8899038082228139811380078000444c81c04111409cc05c4003c000222640e02088a044600e2000e00011120077207460445022300700000889003b903a28222811180380000444801dc41d181118088c01c0000222400ee20e8a088c044600e000011120077107450445022400700000889003b883808222811400380000444801d181c901114088c01c0000222400e8c0e46088c044600e000011120074507240445022400700000889003a283920222811180380000444801d141c8c1118088c01c0000222400e8a0e020cd0044800e00001112007450701066702240070,0x8899038083398222813980078000444c81c0419c4199c1114003c000222640e020cce0c8a00e2001e000111320701066705450071000f00008899038083338228003880030000444c81c04199c111c01c4003c000222640e020cce088a04e6005e000111320701066704450273000f00008899038083338222813880078000444c81c04199c111405c4003c000222640e020cce088a00e6001e000111320701066704450071000700008899038083228222813980078000444c81c041514111409cc003c000222640e02088a06e604e6001e000111320701044502770273000f,0x889903a283808333813980078000444c81d141c04199c01c400bc000222640e8a0e020cce00e2001e000111320745070104750273000f0000889903a283808232813980078000444c81d141c04111409cc00bc000222640e8a0e02088a04e6001e000111320745066706010071000f0000889903a083808333803880078000444c81d041c0411d4088c003c000222640e820e02088a04e6001e000111320723064504450071000f00008899038283808222813980078000444c81c0419dc199c0104003c000222640e020cee088a04e6005e000111320701067704450273000f,0x889903b883808222813180078000444c81dc41c04111408cc003c000222640ee20e02088a044e001e000111320771070104450223001f0000889903b883338300822280078000444c81dc4199c11140804003c000222640ee20c8a088a0446001e000111320767070104450273000f0000889903b383008222803880078000444c81d941c04111409cc003c000222640e8a0e460cce00e2001e000111320745072304450273000f0000889903a283908333803880078000444c81d141c84111409cc003c000222640e8a0e020cee04e6001e000111320745070106770071000f,0x889903b883a2823a811180078000444c81dc41d141194088c003c000222640ee20e8a088a04e6001e000111320771074504450223000f0000889903b883a28220811180078000444c81dc41d041114088c003c000222640ee20e22088a0446001e000111320771071004450273000f0000889903b883828222811180078000444c81dc41c0419dc1114003c000222640ee20e020cce088a005e000111320771070106670445000f0000889903b883808333822080078000444c81dc41c04199c0104003c000222640ee20e020cc6088a001e000111320771070104450273000f,0x889a038082228113803880078000444d01c041114088c01c4001c000222640eee0e02088a04e6001e000111320775070104450273000f0000889903ba83808220811180078000444c81dcc1dc411140804003c000222640ee60e8a088a04e6001e000111320773074504450223000f0000889903b98380833b822280078000444c81dcc1c04199c1114003c000222640ee60e02088a04e6001e000111320771074507010667000f0000889903b883a28333822280078000444c81dc41d14199c088c003c000222640ee20e8a0cce00e2001e000111320771074506670021000f,0x889a03b883808333822280078000444d01dc41c0411140a00003c000222680ee20e02088a04e6001e000111340745070106670071000f0000889a03a283808222813980078000444d01c0419dc111409cc003c000222680e020cee088a00e2001e000111340701066704450273000f0000889a038083338222803980078000444d01c04199c111401c400bc000222680e020cce088a00e2001e000111340701066700710045000f0000889a038083228222803880078000444d01c0411d4111409cc003c000222680e02088a04e601000008000111340701044502670071000f,0x88b9038083338222819980078000445c81c0411140ccc09cc003c000222e40e02088a066204e6001e00011172070104450223012000400000889c038083338222803880178000444e01c04199c111401c4003c000222700e02088a044e010000e0000111380701044502270071000f0000889c038082228111804000380000444e01c041114088c01c400bc000222700e02088a044600e2001e000111360771070104450223000f0000889b038082228139811180078000444d01e001c04111409cc003c000222680ee60e02088a04e6001e000111340771074504450223000f,0x899a03808222813180880038000044cd01c041114089c05c4003c000226680e02088a044e022000e000011334070104450223017100070000899a03338300822280b88007800044cd0199c18041114044001c0000226680c020a8a088a00e2001e000113340601044501710071000f000088b903b882228199810080078000445c81ccc1c44199c1114003c000222e40e660e020cee088a001e000111720733070106670445000f000088b9039983808222813980078000445c81cc41c04111409cc003c000222e40e460e020cce088a003e000111720723070104450273001f,0x899a03808322822280b88007800044cd01c0419141114044001c0000226680e020c8a02e200e2001e000113340701057504450273000f0000899a038082b8822281398007800044cd01c0411d4088c04400100000226680e02088a04e60300001e000113340701044502730172000f0000899a03808222813980b88007800044cd01c04111409cc04c4003c000226680e02088a04e6024000e0000113340701044502730110007f0000899a03808222813980880038000044cd01c04111409c405c4003c000226680e02088a04e2022000e0000113340701044502630171000f,0x899a03a28380833380b88007800044cd01d141c04199c044001c0000226680e8a0ae2088a0446001e000113340741044502230171000f0000899a0380833b822280b88007800044cd01c0419dc1114044001c0000226680e020cce0ae2088a001e000113340701066705450171000f0000899a0380833382a280880038000044cd01c04199c111405c8003c000226680e020cce088a02e2001e00011334070106670445012000700000899a03808333822280880038000044cd01c04199c05c40104003c000226680e020cce022000e20080000113340701064505450071000f,0x899c03808222811180b88007800044ce01c041114088c044001c00002266822e40ee20e8a0cce001e000113341172077107010645000f0000899a08b903b8832282228007800044cd045c81dc418041114003c0002266822e40e020cea0c8a001e000113341172070106450475000f0000899a08900380832803228038000044cd044581c04191401c4003c0002266822240e8a0ce600e2001e000113341112074506710071000f0000899a088903a2833180388007800044cd044481d14198401c4003c0002266822240e020c8a00e2000e000113340771044502010171000f,0x8aab099a03a88333803880078000455584cd01d04199c01c4003c00022aac26680e460c8a00e2001e000115561334070106670571000f00008aab099a0380833380b880078000455584cd01c04199c044001c000022aac26680e020c8a00e2001e000115561334070104450273003f00008aab099a02b882228100800780004555844d01c04199c01c4003c00022aac22640e020cce04e6001e000115560751044502230120007000008aab03808220811180900038000044ce044581c04111409cc01fc000226700e02088a044e02e2001e0001133807010445022701100070,0x8b9a088903b8832280388007800045cd044481d1419cc01c4003c00022e680e020cce088a02e2001e000117340701066704450110007000008b9a03808222813980b88007800045cd01c04111409cc044001c000022e2426680cce088a02e2001e000117121334066704450110007000008b8908b903b8832281118007800045c4845c81c8c191401c4003c00022e240ee2088a04460262001e000117120741044502230110007000008abb099a03b88222810080078000455d84cd01c04191401c4003c00022aec0e02088a0446024000e0000115561334077106450071000f,0x888903008222811180a080388007c1c04111409cc088c0448020000120e02088a0446022400e200460009070104450223010100710034000400008bba08890391832280388007800045dc844481c8c191401c4003c00022ee40e8a088a0446024000e0000117561334057104450223000f00008ba908890391833380388007800045cd05c48199c111405c4003c00022e682e240cce088a022000e0000117341172077304450201000f00008b9a08b903b8822281008007800045cd045c81c8c191401c4003c00022e6822e40e020c8a00e2001e000117341112077306450071000f,0x8889038083008111804000208002444481c041804088c01dc0104003e22240e020c02044600ea0082001f11120701060102230071004100078889038082228193813980388007c44481c0411140c8c09cc0200001222240e02088a064604e600ea001f111207010445027302270171000f8889038082228139811180c00002444481c041104088c08040200001222240cce0c02064600e20082001f111206670601022301710041000f8889030082a28111803880208007c4448180411d411140c8c01c4003e22240c02088a064600e20082001f111206010445022301710041000f,0x888903808333823a819180208007c44481c041914188c01c40104003e22240e020c8a08ea064600e2001f111207010645047102230041000f8889038083228220811180388007c44481c041904188c111401c4003e22240e020c8208ea04460082001f111207010641044502230071000f8889038083208111803880080003444481c041904088c01c40040001222240e020c4e0c0200e20082001f111207010623044502410071000f888903808300823a811180208007c44481c04180408c001c40104001a22240e020c02044e00e20082001f1112070106010223008000410006,0x8889038803338320811180388007c44481c40191c1904088c01c4003e22240e200c8a0c82044600e2001f111207100641044502230071000f8889038803138300803880208007c44481c40180411d4088c0104003e22240e200c02044600e20082000d111207070601022300710041000f8889038283008111803880208007c44481c0419dc180401040084003e22240e020cee0aea04460082001f111207010677047503230041000f8889038083338320831180388007c44481c04199c190408c001c4003e22240e020cce0c8200e20042001f111207010667057502230041000f,0x8889039183208222811180388007c44481c8c1904111401c40104003e22240e460c0208ea04460082001f111207230601047500710041000f8889039183008222822080388007c44481c8c18041114020001c4001a22240e460c02088a010000e20009111207230601044500800041000f8889039183008222803b80388007c44481c8c1804111401d401c4003e22240e460c02088a00e20082001f11120723060100710041001000068889039183008038802080080002444481c8c11141004090401c4003e22240e460882040200e200200009111207210667060100710041000f,0x8889039183808222813180400002444481c8c1c041114098c01d4003e22240e460e020882044601000009111207230677060100710041000f8889039183388333832280388007c44481c8c19c41914111401c4003e22240e460cce0c820c0200e2001f111207230667064104450071000f8889039183338320803880208007c44481c8c199c1804110401c4003e22240e460cce0c0201000082001f111207230667060100710041000f8889039183228320822280388007c44481c8c1914180401c40104003e22240e460c820c02088a00e2001f111207230641044504410071000f,0x8889039183808333803b80208007c44481c8c1c04199c01d40104003e22240e460e020cce00e20082000f111207230701064506410071000f8889039183808322804000388002444481c8c1c04191401d401c4003e22240e460e020c82088a00e2001f11120723070104450273008000068889039183808222813980400002c44481c8c1c04111409cc0200001222240e460e02088a04e600ee001f111207230701044502730076000f88890391838082228139803a8007c44481c8c1c04111409cc01c4001e22240e460e02088a04e201000009111207230701044502710075000f,0x8889039803338300803880208007c44481ca01c04111409cc01c4003e22240e4e0e0a0882044600e2001f111207270701066700710041000f8889039383808313803880208007c44481c9c1c04111409cc0200003e22240e4e0e02088a04e601000009111207270701044502730075000f8889039383808222813980388007c44481c9c1c04111409c401c4003e22240e4e0e02088a04c600e2001f111207270701044102270071000f8889039383808220811180388007c44481c8c1c04199c190401c4003e22240e460e020cce01000082000d1112072307010667008000410004,0x888903a083338320811800388007c44481d04199c190401c40084003e22240e820cce0a8a044600e2001f111207410667044503230071000f888903a083228320811180388007c44481d0419141104088c01c4003e22240e820c8a0802044600e2001f111207410641047502230071000f888903a08320823a811180208007c44481d0419041114088c01c4003e22240e820c82044600e20020000d1112074106410223007100100004888903a083118300822280388007c44481d04180411d4088c0104003e22240e600e020cce00e20082000d1112073007010445027300710006,0x888903a083918331822280388007c44481d041c8c1914111401c4003e22240e820e460c82088a00e2001f111207410723062304450071000f888903a083918300822280388007c44481d041c8c1114089c01c4003e22240e820e46088a0446010000091112074107100667022300710006888903a08380833b823a81180007c44481d041c04199c188c01c4003e22240e820e020cce08ea0460001f1112074107010667023000710006888903a083808333811380388007c44481d041c04199c088c0200001a22240e820e020cce0446010000091112074107010667022300710007,0x888903a282008120811180388007c44481d041c9c1114089c01c4003e22240e820e4e088a044600e2001f111207410723067706670071000f888903a08391833b823a80388007c44481d041c8c19dc111401c4003e22240e820e460ce00cce00e2001f111207410723067004450071000f888903a083918333832080388007c44481d041c8c199c188c01c4003e22240e820e460cce0c0200e2001f111207410723066704750071000f888903a083918333822280400007c44481d041c8c199c111401c4003e22240e820e460cce00e20020000d1112074107230667007100100004,0x888903a283208311820080388007c44481d14190411c4088c01c4003e22240e8a0c82088a044600e2001f111207450641044102230071000f888903a283208200811180388007c44481d14190409cc088c01c4003e22240e8a0c820482044600e2001f111207450641022300710041000f888903a283118300803880208007c44481d14188c1004090401c4003e22240e8a0c0208ea04460082001f111207450601044102230071000f888903a283008111804000208007c44481d141804088c01c40104003e22240e8a08820482044600e2001f111207450401027302410021000f,0x888903a28380833b813980180007c44481d141c0419dc09cc008c003e22240e8a0e020cee00e20046001f111207450701066700710034000f888903a283808320831180388007c44481d141c0411d409cc008c003e22240e8a0e02088a04e60068001f111207450673064106230071000f888903a283398320811180388007c44481d1419c41914088c01c4003e22240e8a0cce0c82044600e2001f111207450663064102230071000f888903a283308322811180388007c44481d1419841904088c01c4003e22240e8a0c8a0c82044600e2001f111207450641062304450071000f,0x888903a28391833b803880108007c44481d141c8c19cc199c01c4003e22240e8a0e460ce6088a00e2001f111207450723067106670071000f888903a283918338822280388007c44481d141c8c199c198c01c4003e22240e8a0e460cce0cc200e2001f111207450723066304450071000f888903a283918330822280388007c44481d141c8c180401c40104003e22240e8a0e4608ea04e60042001f111207450723047502330071000f888903a28391823a811380388007c44481d141c8c11d4089001c4003e22240e8a0e4608ea044600e2001f111207450723040102410071000f,0x888903b083a28391833380388007c44481d841d141914088c01c4003e22240ea20e460cce088a00e2001f111207510641044502230071000f888903a803a28330811180388007c44481d401d04199c088c01c4001a22240ea00cce0c82044600e2001f111207500641044502230071000f888903a30392023a811180388007c44481d181c8c11d4088c01c4003e22240e8a0e820e460cce00e2001f111207450741064502230071000f888903a28399823a811980388007c44481d141ccc11d4088c01c4003e22240e8a0e4808ea044800e2001f111207450724047502230071000f,0x888903b383208222811180388007c44481d9c1904088c01c40104003e22240ece0c460c0200e20082001f111207670601047502230041000f888903b383008220811180388007c44481d9c180408c001c40104003e22240ece0c02044601000082001f111207670601022300710041000f888903b383008038802080108007c44481d9c10040904088c01c4003e22240eca0e8a0cc2044600e2001f111207630745072306670071000f888903b183a28333811180388007c44481d8c1c8c1914111401c4003e22240ec60cce0c82044600e2001f111207630641044502230071000f,0x888903b88300823a811180208007c44481dc41804111408c001c4001a22240ee20c02088a044e00e2001f1112077106010445022300710007888903b882228220810080118007c44481dc41104088c08040200001222240ece0e8a0ce60c4600e2001f111207670745067302230071000f888903b383a28331811180388007c44481d9c1d141984088c01c4003e22240ece0e820e460cce00e2001f111207670741066702300071000f888903b383a08333803880108007c44481d9c1c8c180401c40104003e22240ece0ce20c8a044600e2001f111207670667064102230071000f,0x888903b883808222811180188003c44481dc4199c1914188c01c4003e22240ee20cce0c82044600e2001f111207710667060104410021000f888903b883338300802080108007c44481dc4191c1904088c01c4003e22240ee20c8a0c82044600e2001f111207710645062304450071000f888903b8832282aa811180388007c44481dc419141514088c01c4003e22240ee20c8a088a066600e2001f111207710645044503230071000f888903b88320823a811180388007c44481dc419041114088c01c4003e22240ee20c82044600e200200009111207710627060104450071000f,0x888903b883918323822280388007c44481dc41c8c1914190401c4003e22240ee20e460c8a08ea00e2001f111207710723064504450080000f888903b883918322822280388007c44481dc41c8c191401c40040001222240ee20e460c82088a00e2001f111207710723060704450071000f888903b883918222810280388007c44481dc41c8c111408040200001222240ee20e200c8e044600e2000d111207710701067704450023000f888903b8838083338222801a0007c44481dc41c041914089c01c4003e22240ee20e020c8a0446010000091112077107010445022300340004,0x888903b883a28333811180400002444481dc41d14199c088c01c4003e22240ee20e8a0cce044600e2000f111207710745066700800023000f888903b883a28333803880118007c44481dc41d141994088c01c4003e22240ee20e8a0ca0044600e2001f111207710745064702230071000f888903b883a28322811180388007c44481dc41d1411d4088c008c003e22240ee20e8a088a05000046001f111207710745044502730023000f888903b88391833a832280388007c44481dc41c8c199c191401c4003e22240ee20e460ca00c8a00e2001f111207710723065004450071000f,0x888903b883a2833b833380108007c44481dc41d1419dc11d408c0003e22240ee20e8a0cee046600e2001f111207710745067702230061000f888903b883a28334011200388007c44481dc41d14199c19840084003e22240ee20e8a0cce0c4600e2001f111207710745066704750230000f888903b883a28333819980388007c44481dc41d14199c0c8c01c4003e22240ee20e8a0cce04e60042001f111207710745066702330071000f888903b883a28333811800388003444481dc41d14199c089c01c4003e22240ee20e8a0cce044800e2001f1112077107450667022300800006,0x888903b983228320811180388007c44481dcc19041114088c01c4003e22240ee40e8c0cce044600e2001f111207720745066702230071000f888903b883b38391832280388007c44481dc41d9c1914088c01c4003e22240ee20eaa0c8a044600e2001f111207710747066702230071000f888903b883a38323811180388007c44481dc41d18199c088c01c4003e22240ee20e8a0e460cee00e2001f111207710745072306670080000f888903b883a28391833380388007c44481dc41d141c8c199c0184003e22240ee20e8a0e460cca00e2001f111207710745072306450071000f,0x888903b983918333832280388007c44481dcc1c8c1914190401c4003e22240ee60e460c8a08ea00e2001f111207730723064504450080000f888903b983918322822280388007c44481dcc1c8c191401c40040001222240ee60e460c82088a00e2001f111207730723044502050071000f888903b983918222810080400002444481dcc1c14111409cc0084003e22240ee60e020cee088a0060001f111207730701067704450023000f888903b98380833b822280108007c44481dcc1c04111409dc0084003e22240ee60e02088a04e600600009111207730701044502730025000f,0x888903b983a2833b811800388007c44481dcc1d1419dc088c01c4003e22240ee60e8a0cee00e20042001f111207730745066706230071000f888903b983a28333813980108007c44481dcc1d14199c08c001c4003e22240ee60e8a0cce044600e2001f111207730745066700710021000f888903b983a28332811180388007c44481dcc1d141914088c01c4003e22240ee60e8a08ea04e60042001f111207730745046502730021000f888903b983a28222813980180007c44481dcc1d14111409cc008c003e22240ee60e8a088a04e60042001f111207730723067506450071000f,0x888903ba83228320811180388007c44481dd419041114088c01c4003e22240eea0c820882044600e2001f111207750601047502230041000f888903ba83008111803880208007c44481dcc1dc4191411140084003e22240ee60ece0e460c8a00e2001f111207730767064502230071000f888903b983a28398033380388007c44481dcc1d141c8c19dc01c4003e22240ee60e8a0e460cce0100001f111207730745072306670071000f888903b983a28391833380308007c44481dcc1d141c8c191401c4003e22240ee60e8a0cee088a0042001f111207730745067702730021000f,0x888903bb83808220813980108007c44481ddc180411d4088c0104003e22240eee0c02088a00e20042001f111207770601044102230071000f888903bb83008111803880208007c44481ddc10040904088c01c4003e22240eea0ee60c8a044600e2001f111207750771072306450071000f888903ba83b88328011180388007c44481dd41dc4191c088c01c4003e22240eea0ee20c8a044600e2001f111207750771044502010023000f888903ba83a28339831180388007c44481dd41d14198c088c01c4003e22240eea0e02088a04e60046001f111207750701044102230023000f,0x888903bb83b883a2833380108007c44481ddc1dc4191c088c01c4003e22240eee0ee20c8a044600e2001f111207770745067306230071000f888903bb83a28339811180388007c44481ddc1d141984088c01c4003e22240eee0e8a0842044600e2001f111207770745040102730021000f888903bb8380833b802080108007c44481ddc1c04199c11040084003e22240eee0e020cce00820042001f111207770701066104450021000f888903bb83808222813980180007c44481ddc1c04111409cc008c003e22240eee0e02088a04e60042001f111207770701044502410021000f,0x888b039183808222811180400038444581c8c1c041114088c02000102222c0e460e020882044600e2001f1116070106010445022300800070888b038083008111803880208007c44581c0411140c8c09cc01c4003e222c0e02088a04e6044602e2001f1116070104450273022301100070888b038082208111810080388007c44501dc41d14199c088c01c4003e22280e8a0e4608ea044600e2001f1112078007010445027300230004888903c003228320811180388007c44481e0019041114088c01c4003e22240eee0ee60e460c8a00e2001f111207770773064502230071000f,0x888b039383808222811380400038444581c9c1c041114088c020001c2222c0e460e0a088a0446010000e11116072307010667044500800070888b039183808333803880208007c44581c8c1c041140088c020001c2222c0e460e02088a0500010000e11116072307010445027300800070888b039183808222813980400007c44581c8c1c04111409cc02000012222c0e460e02088a04e600ea001f111607230701044502730071000f888b039183808222813880388007c44581c8c1c041114098c01c4003e222c0e460e02088a0460010000e11116072307010445022700800070,0x888c038083008111803880208007c44581e001c041114088c01c4008a222c0ee60e46088a040200e2001f111607730701044502730021000f888b03b883a28333811180388007c44581dc41c8c1114080401c4003e222c0ee20e020c8a044600e2001f1116077107010445022300800022888b03b883008222811180388007c44581dc41104088c080401c4003e222c0e8a0e4608ea044600e2001f1116074507230445022300800070888b03a283808333811180400038444581d041c8c1114088c01c4003e222c0e820e020cce044600e2001f111607270701044502730071000f,0x8890039183808222813980388002c44801c8c1c041114088c01d801c222400e020cce088a044602e400e111200701054604450273022300708890038082830222813981118038444601dc41d14199c088c01c4003e22300ee20e020cce088a046000e1111807710601044502230071000f888c03a283808333811180400038444601d041c04199c088c01c4003e22300e460e020cce088a010000e1111807230701066700710041000f888c039183808222813980388007c44601c8c1c041114088c020001c222300e200e020cce044600e200811118070106010445022300800070,0x889003b883808334022281120038444801dc41c04199c1114089001c222400e8c0e04088a04e6044600e11120074607010445027302230070889003a28391823a811180388000c44801d141c8c1114088c01c801c222400e8a0e020cce044600e400e11120074507010445027402240070889003a283808222813a01118038444801d141c04111409cc089001c222400e8a0e02088a044600e200671120072407020475044502230070889003920380823a822281120038444801c901c0411d41114088c01c222400e460e020cce088a00e400e11120072307010446044502730070,0x889903a28380833b813980108007c44c81d141c0419dc088c01c4003e22640e8a0e020cce04e600e2001f113207450701047502730223000f889903a283808222813981208007c44c81c8c1c0419dc111409cc003e22640e460e020cee088a00e2001f113207230701047504450273000f889903908380833b822281398007c44c81c401c0419dc111409cc003e22640e020cee0c02088a04e6001f113207010677060104450071000f8899038083338300803880208007c44801dc81c08199c1114088c01c222400ee40e020cce088a044600e11120077107450667022300710001,0x889903b88380833b822281398007c44c81dc41c0419dc1114088c003e22640ee20e020cce0cc2088a001f113207710701066704450273000f889903b883808333822081118007c44c81dc4199c1804111401c4003e22640ee2088a088204460402001f113207670701067704450071000f889903b383808333803880208007c44c81d9c1c04111409cc01c4003e22640e8a0e4608ea044600e2001f113207450723044502730071000f889903a28380833b833380388007c44c81d141c0419dc111409cc003e22640e8a0e020cee04e60446001f113207450701067702730071000f,0x889903b983a28222811180388007c44c81dcc1c0419dc111409cc003e22640ee60e020cee088a0446001f113207730701067704450071000f889903b98380833b822280108007c44c81dcc1c04199c111409cc003e22640ee60e020cce088a00e2001f113207730701047504450273000f889903b98380823a822281118007c44c81dcc1c041194111409cc003e22640ee60e02088a088204e6001f113207730701044504410223000f889903b983808222813980080002444c81dc41d14199c088c01c4003e22640ee20e8a088a04e60446001f113207710701067706670445000f,0x889903bb8380833b822281398007c44c81ddc1c0419dc111401c4003e22640eee0e020cce088a00e2001f113207770701044502730223000f889903bb83808222813980388007c44c81ddc1c04111409cc0084003e22640eee0e02088a044600e2001f113207750773070104450223000f889903ba83b88222811181008007c44c81dd41c04111409cc088c003e22640ee60ee20e8a088a0446001f113207730771070106670445000f889903b983a28380822281398007c44c81dcc1d14111409cc088c003e22640ee60e8a088a04e600e2001f113207730745044502730021000f,0x889a03b883a28222811180388007c44d01dc41c04199c11140200003e22680ee20e020cce088a00e2001f113407710701047504450223000f889a03b883808222822081118007c44d01dc41c041114088c0200001222680e8a0e020cce010000e2001f113407450701047502230071000f889a03a283808222814000388007c44d01d141c04111409cc0200003e22680e8a0e02088a04e600e2001f113207770773070104450273000f889903bb83b98380822281118007c44c81ddc1dc41c04199c1114003e22640eee0ee20e02088a0446001f113207770745070104450273000f,0x88b9089003b88380833382228117c45c844801d141c04111409cc08be22e40ee20e8a088a06660446001f117207710701066704450333000f88b9039983888333822280388007c45c81ccc1c0419dc111401c4003e22e40e660e020cce088a00e2001f117207230701066704450071001f88b9038083338222819980388007c45c81c04199c1114088c048001c222e40e02088a088206660446001f113407800701066704450071000f889a03c003808222811180388002444d01dd41dc41c041114088c003e22680eea0e02088a044600e2001f113407710745044502230080000f,0x899a038082280222813980b88007c4cd01c041140111409cc044001c226680e02088a0882044602e2001f1334070104450273017100100004899a03808222813980880038800244cd01c04111409cc041401c4003e26680e02088a04e6020201000009133407010445022701710071000f899a03808222811180c000b8800244cd01c041114088c060001c4001226680e02088a044602ea02e2001f133407010445022301750071000f899a03808222811180b880388003c4cd01c041114088c044001d401c226680e02088a0446020a010000e1133406670601044501710071000f,0x899a038082a2822281398088003844cd01c041514111409cc0200003e26680e020a8a088a04e600e2001f133407010545044502730031000f899a038082a28222813880388007c4cd01c0415141114098c01c4003e26680e020a8a088a044600e2007f133407010545044102230071000f899a038082830222813980388007c4cd01c0414181114088c020001c226680e020a0208ea088a04e6001f133407010475044502730171000f899a0380823a822281398088003844cd01c0411d4111409cc0440003e26680e0208ea088a0460022000e11334070104750445022301100040,0x899a038082ba8222813980388007c4cd01c0415d4111408c005c4003e26680e020aea088a046000e2001f133407010575044502230171000f899a038082ba8222811180388007c4cd01c0415d41114088c0104003e26680e020aea088a040202e2001f133407010575044502010071000f899a038082b88222822081118007c4cd01c041554111409cc01c4003e26680e020aaa0882044600e2001f133407010546044502730071000f899a038082a2823a822281398007c4cd01c04151411d4088c05c4003e26680e020a8a08a004e600e2001f133407010545044502730171000f,0x899a038083338222809880388007c4cd01c04199c11140440020001c226680e020cce088a022000e200c11334070106670445011000710040899a03808322822280b880388007c4cd01c0415d81114088c05c8003e26680e020aec088a044600e2001f133407010575057104450223000f899a038082ba82a2822281398007c4cd01c0415d411d4111409cc003e26680e020aea08ea04460082001f133407010575045002230171000f899a038082ba8228011180388007c4cd01c0415d411140dcc088c003e26680e020aea088a04e60446001f133407010575044502730171000f,0x899a0380833382a2803880208007c4cd01c04199c11d41114044001c226680e020cce088a06e602e2001f133407010667044502730171000f899a03808333822281398088003844cd01c04199c1114060005c4003e26680e020cce088a0300022000e1133407010667044501800071000f899a03808333822280b900388007c4cd01c04199c111405c404c4003e26680e020cce088a02e2022000e1133407010667044501710071000f899a03808333822280b880308007c4cd01c04199c111405c40104003e26680e020cce088a02c200e2001f133407010667044501410071000f,0x899a03a28380833380b880388007c4cd01d141c04199c050401c4003e26680e8a0e02088a04e602e2001f1334074507010445027301100070899a03a082a28222811180388007c4cd01c0419dc15d4111401c4003e26680e020cee08ea088a022000e1133407010677044502730171000f899a0380833b822281398088003844cd01c0419dc111405c401c4003e26680e020cce0aea0a8a00e2001f133407010667057504450171000f899a0380833382ba822280388007c4cd01c04199c15c4111401c4003e26680e020cce0aa2088a00e2001f133407010667054501710071000f,0x899a088903a28300803880208007c4cd044481d141004090401c4003e266822240e820cce0c8200e2001f133411120741064104450071000f899a088903a08300822280388007c4cd044481c04199c190401c4003e266822240e020c8a0c8200e2001f133411120701064104450071000f899a088903808300823a80208007c4cd01dc41d141114088c05c4003e26680ee20e020cce088a02e2001f1334077107010667044501200070899a03b88380833382228088003844cd01dc41c0415d41114088c003e26680ee20aaa088a040200e2001f133407710545044502010071000f,0x899a089003a2838083338040003844cd044801d141c04111409cc01fe266822240eea0ee20c8a00e2001f133411120773074506770071000f899a088903b983a2833380388007c4cd044481dc41d1419dc01c4003e266822240ee20e8a0cce0100001f133411120771074506670071000f899a088903b883a2833280388007c4cd044481dc41d14191401c4003e266822240ee20c8a0c8200e2001f133411120771064104450071000f899a088903b383a0833380388007c4cd044481d9c180401c40104003e266822240ec20e8a0cce00e2001f133411120745074106670071000f,0x899a08b903a28391833380388007c4cd045c81d141c0419dc09cc003e266822e40e8a0e020cee00e2001f133411720745070106670273000f899a08b903a28380833380388007c4cd045c81d141c04191401c4003e266822e40e8a0e0208ea04e6001f133411720745060104450071000f899a08b90380833382a280388007c4cd045c81c04199c11140dc4003e266822e40e020cce088a02e2001f1334117207010667044501100070899a08b9038082ba822281118007c4cd045481d141c04199c01c4003e266822400ee20e8a0cce00e2001f133411200771070106670445007f,0x899a08b903b983a2822281398007c4cd045c81dcc1c0419dc1114003e266822e40ee60e020cce088a001f133411720771074507010667000f899a08b903b883a2833380388007c4cd045c81dc41d1411d4088c003e266822e40ee20e8a088a04e6001f133411720771070106770445000f899a08b903b88380833382228007c4cd045c81dc41c0419941114003e266822e40ee20e020c8a088a001f133411720771070104450227000f899a08b903b88380822281118003c4cd045c81dc4199c18041114003e266822e40ee2088a08820402001f133411720767060104450071000f,0x8aab03b882228199810080388007c55581d4411140ccc088c01c4003e2aac0e02088a066604e600e2001f15560701044502730223012000708aab038082208199811180388007c4dd04cd01c04199c111405c4003e26e826680e020cce088a022000e1137413340701057504450223000f899c08b903b88380822281138007c4ce045c81dc41c041114088c003e26700e02088a044e02e200e2001f133807010445022301710071000f899a08b903bb8380822281398007c4cd045c81dd41dc411140804003e266822e40eea0e02088a04e6001f133411720775070104410223000f,0x8aab099a0380833382b880388007c55584cd01c04199c154401c4003e2aac26680e020cce02e200e2001f155613340701060100710041000f8aab099a038082b8822281398007c55584cd01c0415c41104088c003e2aac26680e02088a04e602e2001f15561334070104450273011000708aab099a03808220810080388007c555844c81dcc1c04111409cc003e2aac22400e460e02088a04e600ff155611120773072306450071000f8aab088903b88391832280388007c555844481d441c8c199c01c4003e2aac22240e820e460cce00e2001f155611120723060100710041000f,0x8abb099a03b88380822081118007c55d84cd01d141c0419dc01c4003e2aec26680e8a0e0208ea04e6001f157611720701044503330223000f8abb089903b98380822281398007c55d81dc41c0411140ccc088c003e2aec0e02088a0666044600e2001f155613341172077107010667000f8aab099a03b883a2833380388007c55584cd01dc41c04191401c4003e2aac26680ee20e02088a0446007f155613340771060104450071000f8aab099a03b88220810080388007c55584cd01d441c04199c01c4003e2aac26680e820e020cce00e2001f155613340710070104450273007f,0x8b89099a08b903b8833382228007c5c484cd0199c111405c401c4003e2e2426680aea088a044602e2001f171213340575044502230071000f8b8908b903b883a2833381118007c5c4845c81dc419141114088c003e2e2422e40e8a0e460cce00e2001f171211720723064504450071000f8b8908b903808228022281398117c5c4845c81c04111409cc089c003e2e24222c0e46088a0446010000e1157613340775070104450273000f8abb099a03b98380822281398007c55d84cd01dc41d1411d4088c003e2aec26680ee20e020cee088a001f157613340771070104450273000f,0x8ba9088903918333822280388007c5cd05c4845c81dc4199c1114003e2e682e240cce088a02e200e2001f173411720773074504450223000f8b9a08b903b98380833382228007c5cd045c81dc41d141114088c003e2e6822e40ee20e020cce088a001f173411720745072306670071000f8b9a08b903a28380833380388007c5cd045c81c8c1914111401c4003e2e6822e40e020c8a088a00e2001f173411120773074506670071000f8b9a088903b98322822280388007c5cd044481dc41d14199c01c4003e2e6822240ee20c8a088a00e2001f173407010667044501710071000f,0x8bb90bab08890391833380388007c5dc844481dd41914088c01c4003e2ee422240e8a0e460cce00e2001f177211120745064502230071000f8bb9088903918322822280388007c5dc81c04199c1114088c048001c22eac2e6822e40ee2088a0446001f175617341172070106670071000f8bab0b9a088903b8833380388007c5d585c4845c81dc4199c088c003e2eac2e2422e40e460cce00e2001f175611120773072306670071000f8bab088903b98391832280388007c5d5844481dc41c8c199c01c4003e2eac22240ee20e460c8a00e2001f175611120745066302230071000f,0x8bbc099a03808222813980b88007c5de04cd01c04111409cc044001c22ef022240e820e460cce00e2001f177811120723060100710041000f8bbc03808222811180b880988007c5de01c041114088c04c401c4003e2ee822240e8a0e460cce00e2001f177411120723064504450071000f]

def layer6 : Array Nat := #[0x88890380822282108139800780000000444481c04111409cc00d0003c0000000222240e02088a04e6006000080000000111120701044502730025000f00000000888903808222811380b8800780000000444481c041104089c01c4003c0000000222240e0208820446010000080000000111120601044503230071000f00000000000088b9038082228111801f800000000000444d01c04111409cc003c00000000000222640e02088a04e6005e0000000000011132070104450273000f00000000000088900380822281140038000000000000444601c04111408c001c000000000000222240e8a0c4600e2001e0000000000011112072306450071000f,0x88890391832280388008000200000000444481c8c1804111401c4003c0000000222240e46088a048200e2001e0000000111120723044502050071000f0000000088890382822081118038800780000000444481c0419dc01040084003c0000000222240e020ce6088a0042001e0000000111120701066700510021000f0000000088890380832380388010800780000000444481c041914188c01c4003c0000000222240e020c8a064600e2001e0000000111120701064502330071000f0000000088890380832281138038800780000000444481c041914089001c4003c0000000222240e020c8a00e20046001e0000000111120701062700710041000f,0x888903a0822281120038800780000000444481d041114088c020000100000000222240e82088a044600e2001e0000000111120730070106470071000f0000000088890391838083238038800780000000444481c8c1c04191401c4003c0000000222240e460cea0c8a00e2001e0000000111120723066706450071000f0000000088890391832283008038800780000000444481c8c191411d401c4003c0000000222240e460c8a088a00e2001e0000000111120723064502730071000f0000000088890391832281388038800780000000444481c8c1914020001c4003c0000000222240e460c8a00e20082001e0000000111120723064500710021000f,0x888903a2821081118038800780000000444481d14100409cc0084003c0000000222240e84088a044600e2001e0000000111120741072306670071000f00000000888903a0833381180038800780000000444481d04199c01c40084003c0000000222240e820c8a044600e2001e0000000111120741062304450071000f00000000888903a0823a81118038800780000000444481d041194088c01c4003c0000000222240e8208aa044600e2001e0000000111120741044702230071000f00000000888903a0822301118038800780000000444481d04111409cc0084003c0000000222240e82088a046600e2001e0000000111120741044502270071000f,0x888903a2839183008038800780000000444481d141c8c11d409cc003c0000000222240e8a0e420cce00e2001e0000000111120745070106270071000f00000000888903a2833983118038800780000000444481d1419cc088c01c4003c0000000222240e8a0cc6044600e2001e0000000111120745066102230071000f00000000888903a2831183008038800780000000444481d14188c11c401c4003c0000000222240e8a0c4604e600e2001e0000000111120745062300800071000f00000000888903a2831180388020800780000000444481d14188c01c40084003c0000000222240e8a08e2044600e2001e0000000111120745044102230071000f,0x888a03a0822281118038800780000000444501c041914088c01c4003c0000000222240eea0e8a0c4600e2001e0000000111120773072306450071000f00000000888903b9832281118038800780000000444481dc41d14199c0084003c0000000222240ee20e460c8a00e2001e0000000111120771064702230071000f00000000888903b8832281118038800780000000444481dc411140804008c003c0000000222240ece0e8a0c4600e2001e0000000111120767072306450071000f00000000888903a8038083138038800780000000444481d141c8c19dc01c4003c0000000222240e8a0e460c8a00e2001e0000000111120745072306230071000f,0x88900380822281118038801980000000444801c041114088c01c400840000000222300e020cce088a046000e00000000111180701044502230080007000000000888b03a0822281118038800780000000444581c8c1114080401c4003c00000002222c0e020c8a044600e2001e0000000111160701045002230080007000000000888b0380822281398010800780000000444581c041114089c020001c000000002222c0e02088a044602e2001e0000000111160701044502230110007000000000888b0380822281118040003800000000444581c041114088c0200010000000002222c0e02088a044600e2005e0000000111160701044102230071000f,0x88900380833402228111803800000000444801c04199c1114089001c00000000222400e020a8c088a044600e0000000011120070105060445022300700000000088900380823b02228111803800000000444801c0411d41114089001c00000000222400e02088c044600e200800000000111200701044502740224007000000000889003808222813a0111803800000000444801c04111409cc089001c00000000222400e02088a044800e200800000000111200701044502240071002000000000889003808222811180b9003800000000444801c041114088c01d801c00000000222400e02088a044600e4008000000001112007010445022300710041,0x889003b8838082228112003800000000444801d181c081114088c01c00000000222400e8c0e02088a044600e00000000111200745070204450223007000000000889003a2838082228112003800000000444801d041114088c01c400040000000222400e480e04088a044600e0000000011120072407010445022400700000000088900391838102228111803800000000444801c8c1c041114089001c00000000222400e040cce088a044600e0000000011120070204750445022300700000000088900381022281398111803800000000444801c081114088c01c401000000000222400e04088a044600e2004000000001112007010668044502240070,0x88990380822281398008000200000000444c81c04111409c4088c003c0000000222640e02088a04c600e2001e0000000111320701044502330071000f0000000088990380822281138038800780000000444c81c041114089001c4003c0000000222640e02088a044602e2001e0000000111320701044502230073000f0000000088990380822281118039000780000000444c81c041114088c01c400bc0000000222640e02088a044600e2003e0000000111320701044502230071000f0000000088990380822281118028800780000000444c81c041114080c01c4003c0000000222400ee40e04088a044600e000000001112007710702044502230070,0x88990380833382228038800780000000444c81c04199c01c40104003c0000000222640e020c8a044600e2001e0000000111320701062304450071000f0000000088990380823a82228139800780000000444c81c0411d4088c0104003c0000000222640e0208e2088a0446001e0000000111320701046504450273000f0000000088990380822381118038800780000000444c81c041118088c01c4003c0000000222640e02088a080204e6001e0000000111320701044502730223000f0000000088990380822281398100800780000000444c81c04111409cc01c400bc0000000222640e02088a04e600e2001e0000000111320701044502730041000f,0x889903b8822281118100800780000000444c81d141c04199c01c4003c0000000222640e8a0e02088a04e6001e0000000111320745040102230071000f00000000889903a0822281118038800780000000444c81c8c1c04111409cc003c0000000222640e46088a040200e2001e0000000111320721070104450273000f0000000088990388822281118038800780000000444c81c401c04111409cc003c0000000222640e04088a044600e2001e0000000111320701067704450273000f0000000088990380833b82228038800780000000444c81c04199c114001c4003c0000000222640e020cce088a04e6001e0000000111320701066704450071002f,0x889a0380822281400038800780000000444d01c04111409cc088c003c0000000222680e02088a04e60100001e0000000111340701044502730071000f00000000889a0380822281180038800780000000444d01c041114088c01cc003c0000000222680e02088a044600e2005e0000000111340701044502230071000f00000000889a0380822281008038800780000000444c81dcc1c04111409cc003c0000000222640ee60e02088a0446001e0000000111320771074504450223000f00000000889903b8838802228111800780000000444c81dc41c04199c1114003c0000000222640ee20e02088a04e6001e0000000111320771070104450223000f,0x88b90380833b82228119800780000000445c81c04199c111408cc003c0000000222e40e020cce088a0446003e0000000111720701044503330223000f0000000088b90380822281988111800780000000445c81c04111409cc08cc003c0000000222e40e02088a04e60446003e0000000111720701044502730031000f0000000088b90380822281198020800780000000445c81c041114088c048001c00000000222e40e02088a044600e2007e0000000111720701044502230041001f0000000088a00380822281118038800080000000444d81c041114088c01c4003c0000000222680ee20e02088a0446001e0000000111340701066704450071000f,0x899a038082228139808800380000000044cd01c04111408c005c4003c0000000226680e02088a0460022000e00000000113340701044502230172000f00000000899a03808222811180b880078000000044cd01c041114080405c4003c0000000226680a02088a040200e2001e0000000111721120070104450273022f0000000088b90889039183228038800780000000445c81ccc1c441114088c003c0000000222e40e660e02088a0466001e0000000111720733070104450223000f0000000088b90398838082228111800780000000445c81c8c1c041114088c007c0000000222e40e220cce088a0446001e0000000111720711044502230041000f,0x8aab038082228111809000380000000044cd045c81dc411140804003c00000002266822e40e020c8a00e2001e0000000113341120070106450071000f00000000899a0890038082228139803f8000000044cd044481dc4191401c4003c00000002266822240e8a0c4600e2001e0000000113341112074506010071000f00000000899a088903a08333803880078000000044cd044481c8c191401c4003c00000002266822240e020c8a00e2001e0000000113340701066705450071000f00000000899a03808333822280b880078000000044cd01c04199c1114044001c00000000226680e020ae2088a0446001e0000000113340701044502730171000f,0x8b89099a0222811180b880078000000045c4844c81dc41114088c003c000000022e2422240e460c8a00e2001e00000001171207710445022301200070000000008b8903a282228111808800380000000045c48199c1114088c05c4003c000000022e240cce088a0446022000e00000000117120445022301710041000f000000008b890222811180a0803880078000000045c481114088c044001c40100000000022aec26680e02088a04e6001e0000000115761132070104450273000f000000008aab099a0380832280388007800000004555844c81c04199c01c4003c000000022aac22640e02088a04e6001e0000000115561112072306450071000f,0x88890380822281118038801380078000444481c041114088c01c4008c0014000222240e02088a044600e20042000e0001111206670601044503230071000f0000888903008222811180b880388007800041c041114088c0448020001c40010000000022ee40e02088a0446024000e00000000117561112072306670071000f000000008bab088903918322803880078000000045cd05c481114088c05c4003c000000022e682e24088a0446022000e00000000117341112074506230071000f000000008b9a088903918322803880078000000045cd044481c04191401c4003c000000022e680e02088a044602e2001e00000001173407010445022301100070,0x888903808222811380b8803880078000444481c041114089c01c4009c003c000222240e02088a044e00e20046001e000111120701044502230201007100070000888903808222811180c000b880020000444481c041114088c060001c40010000222240e02088a044603000082001e0001111207010445022301750071000f0000888903808222811180b9002080078000444481c041114088c05c402000010000222240e02088a044602e20082001e0001111207010445022301420071000f0000888903808222811180a0803880078000444481c041114088c01c400d00010000222240e02088a044600e20062000e00011112070104450223007100300006,0x88890380822281398111804000030000444481c04111409cc088c02000014000222240e02088a04e604460100000800011112070104450273022300710007000088890380822281398111803380078000444481c04111409cc088c00c00010000222240e02088a04e60446004a001e0001111207010445027301710021000f000088890380822281398040001180020000444481c04111409c4089c01c4003c000222240e02088a04e20446010000080001111207010445026700710023000f000088890380822281318113803880078000444481c041114098c088c02000010000222240e02088a048a044600e2001e00011112070104450230020100710006,0x88890380822281998139803880078000444481c0411140cc009cc01c4003c000222240e02088a064e044e00e2001e0001111207010445032402730071000f000088890380822281918139803880078000444481c0411140c8c09c401c4003c000222240e02088a064604c600e2001e0001111207010445032302270071000f0000888903808222813b8139801080078000444481c04111409cc08c005c4003c000222240e02088a04e6046000e2000c0001111207010445027302280071000f000088890380822281398113804000078000444481c04111409cc089c02000010000222240e02088a04e6044e00ea001e0001111207010445027302270071000f,0x88890380830082228111803880038000444481c0415d81114088c01c4003c000222240e020aea08ea04460082001e0001111207010575044502230071000f00008889038082ba82228111802080078000444481c0415541104088c01c4003c000222240e020a8a088a04e60042001e0001111207010545044102230071000f00008889038082a082228111803880078000444481c041200111409cc088c0010000222240e0208ea088a04e6046000040001111207010475044502730023000f000088890380823a81918111802080078000444481c0411d4088c05c40104003c000222240e0208ea0446028200e2001e0001111207010471044502730230000f,0x88890380832281118038802280078000444481c041914088c01c400400018000222240e020c8a044600e20020000a00011112070106450223007100100004000088890380832082228111803880078000444481c04189c1804111401c4003c000222240e020c4e088a04e600e2001e0001111207010623047502230041000f000088890380831182388222813980078000444481c04188c111409cc0200003c000222240e020c46088a04e600e2001e0001111207010623044502710071000f000088890380831182228131803880078000444481c04180411d4088c0104003c000222240e020c02088a046000e2000c0001111207010601044502270071000f,0x88890380832a82228111803880078000444481c0419181114088c01c4003c000222240e020c8a0c46088a00e2001e0001111207010645047502230041000f000088890380832282280111803880020000444481c04191411140c8c01c4003c000222240e020c8a088a04e60042001e0001111207010645044502330071000f000088890380832282228112003880078000444481c0419141114088c01c4003c000222240e020c8a088a00e20046001e0001111207010645044102230071000f000088890380832282028111803880078000444481c041914088c05c401c4003c000222240e020c8a0446010000e200080001111207010645022300750071000f,0x88890380833381918038802080078000444481c04199c08c001c401040018000222240e020cce044e00e20082001e0001111207010667022301710041000f0000888903808333811180a0803880078000444481c04199c088c020001040018000222240e020cce04460100008200080001111207010667022300770041000f00008889038083338111803a802080078000444481c04199c088c01c40104001c000222240e020cce00e2008a0046001e0001111207010665044102230071000f000088890380833183118222803880078000444481c04198c111408c001c4003c000222240e020cc6088a044600e2001e0001111207010661044502230071000f,0x88890380833382228191803880078000444481c04199c111409cc00c0003c000222240e020cce088a04e60046001e0001111207010667044502730021000f00008889038083338222811800b880078000444481c04199c111405c40084003c000222240e020cce088a00e60046001e0001111207010667044500730021000f000088890380833382228038801a00078000444481c04199c111401c400c00018000222240e020cce088a00e2006000040001111207010667044500710027000f000088890380833382228038801180078000444481c04199c111401c40084001c000222240e020cce0882046000e2001e0001111207010667044102230071000f,0x888903808338023a8111802080078000444481c04199c1914188c01c4003c000222240e020cce0c8a00e20042001e0001111207010667062300710041000f000088890380833382a28191803880078000444481c04199c151408c001c4003c000222240e020cce0a8a00e20042001e0001111207010667048002230041000f0000888903808333823a8118002080078000444481c04199c11d4088c0144003c000222240e020cce08ea04460082001e0001111207010667047102230041000f000088890380833382280038801080030000444481c04199c111c01c40084003c000222240e020cce088a066600e2001e0001111207010667044503240071000f,0x88890380833b82228191803880078000444481c0419dc111409cc00c0003c000222240e020cee088a04e60046001e0001111207010677044502730021000f000088890380833b82228038801180078000444481c0419dc1104088c01c4003c000222240e020cea08ea04460082001e0001111207010673063004450071000f000088890380833983118222804000078000444481c0419cc188c111401c4003c000222240e020ce608e2088a0460001e0001111207010673044502730021000f000088890380833982228118003880078000444481c0419cc1114088c01c4003c000222240e020ce20c46088a00e2001e0001111207010671044502230061000f,0x88890390832282228111803880078000444481c4419141114088c01c4003c000222240e200e020c8e044600e2000c0001111207100701062700710041000f000088890388033882228111803880078000444481c4019841114088c01c4003c000222240e200c4e0c02088a00e2001e00011112071006010445022300710006000088890382838082208111803880078000444481c0c19141114088c01c4003c000222240e040c8a088a044600e2001e0001111207010680047502230041000f000088890380833b83338020801080078000444481c0419dc1200088c0104003c000222240e020cee08ea04600082001e0001111207010677047502230041000f,0x88890391832282228038801080078000444481c8c1914088c01c400400010000222240e460c0208ea088a00e2001e0001111207230601045004450071000f000088890391830082228139803880078000444481c8c18041114020001c4003c000222240e460c02088a00e200c2001e0001111207230601044500710041000f000088890391830082228038800800030000444481c8c1804111401c400400010000222240e46088a0402010000e200080001111207210701066700710041000f000088890390838082328222813980078000444481c841c04111409cc01c4003c000222240e420e02088a04c600e2001e0001111207210667060104450071000f,0x88890391838082228113803880078000444481c8c1c041114088c01c4001c000222240e460e02088a040a00e2001e0001111207230677060104450071000f000088890391833883008222803880078000444481c8c199c1914180401c4003c000222240e460cce0c0208a000e2001e0001111207230667060104450071000f000088890391833383008038802080078000444481c8c19141804111401c4003c000222240e460c8a08ea044600e2001e0001111207230645044502730071000f000088890391832282228138803880078000444481c8c19141114088c01c4003c000222240e460c8a088a010000e2001e0001111207230645044500710041000f,0x8889039183808222813a003880078000444481c8c1c04111409cc05c4003c000222240e460e02088a04e60100001e00011112072307010445027300800004000088890391838082228139803a80078000444481c8c1c04111409cc01cc003c000222240e460e02088a04e600e4001e0001111207230701044502730071000f000088890391838082228139803080078000444481c8c1c04111409c40200003c000222240e460e02088a04e200e2001e0001111207230701044502670071000f000088890391838082228131804000078000444481c8c1c041114098c01c4003c000222240e460e02088a048200e2001e0001111207230701044502280071000f,0x88890391838083280222803880078000444481c8c1c04191c111401c4003c000222240e460e020c8a08ea00e2001e0001111207230701064504450071000f000088890391838083228139803880078000444481c8c1c04191409c401c4003c000222240e460e020c8a010000e2001e0001111207230701064500710041000f000088890391838083228038800800020000444481c8c1c04189c111401c4003c000222240e460e020c0e088a00e2001e0001111207230701047504450263000f000088890391838082328222813980078000444481c8c1c04111809cc01c4003c000222240e460e02088a04ee00e2001e0001111207230701044502740072000f,0x88890391838083338223803880078000444481c8c1c04199c111801c4003c000222240e460e020cce088a02e2001e0001111207230701066704450073000f000088890391838083338222803900078000444481c8c1c04199c111401c4003c000222240e460e020cce088a00e2000e0001111207230701066704410071000f000088890391838083338040002080078000444481c8c1c04199c01c40144003c000222240e460e020cce00e2008a001e0001111207230701066700710041000f000088890391838083328222803880078000444481c8c1c04198c111401c4003c000222240e460e020cc2088a00e2001e0001111207230701065006450071000f,0x88890391838282228139803880078000444481c8c1c141114089c01c4003c000222240e460e0a088a044600e2001e0001111207230702066704450071000f000088890391838102228139803880078000444481c8c1c0419dc111401c4003c000222240e460e020cee00e20082001e0001111207230701067506450071000f0000888903918380833a8222803880078000444481c8c1c0419cc111401c4003c000222240e460e020ce2088a00e2001e0001111207230701066804460071000f000088890391838083340222803880078000444481c8c1c04199c191401c4003c000222240e460e020cce0a8a00e2001e0001111207230701066704550071000f,0x88890394038082228114003880078000444481c9c1c04199c111401c4003c000222240e4e0e020c4e088a00e2001e0001111207270701045002270071000f00008889039383808222813b803880078000444481c9c1c04111409cc01c4003c000222240e4e0e02088a046000e2001e0001111207270701044502270071000f000088890392038103338222803880078000444481c901c08111409cc01c4003c000222240e480e020cd0088a00e2001e0001111207240701066704450071000f00008889039203808222813a003880078000444481c901c04111409cc01c4003c000222240e460e220cce088a00e2001e0001111207230706044502230071000f,0x888903a08222811180b8802080078000444481d041114088c050401c4003c000222240e82088a0446022000e2001e0001111207330711066704450071000f0000888903998380833b8222803880078000444481ccc1c04199c111401c4003c000222240e660e02088a04e600e2001e0001111207310701044502730071000f000088890398038083338222803880030000444481cc01c04199c01c40104003c000222240e600e0208ea088a04e6001e0001111207300701044502730071000f000088890398038082228131803880078000444481cc01c04111408c001c40018000222240e600e02088a044600e2000c0001111207300667060104450071000f,0x888903a0833802228111803880078000444481d04199c11d4088c01c4003c000222240e820cce08ea04460082001e0001111207410667045002230071000f0000888903a0833382228118003880078000444481d04199c1114088c01c4003c000222240e820cce0882044600e2001e000111120741066702230071001000060000888903a0833381118038800800020000444481d04198c1114088c01c4003c000222240e820c8a088a044600e2001e0001111207410641044502230071000f0000888903a0831182228111803880078000444481d0415141114088c01c4003c000222240e820a82088a044600e2001e0001111207410445022301710071000f,0x888903a0838882228111803880078000444481d041c4011d4088c01c4003c000222240e820e20088a044600e2001e0001111207410705044502230071000f0000888903a0838182228111803880078000444481d041c081114088c01c4003c000222240e820e020cce046000e2001e0001111207410701066700710021000f0000888903a0838083118222803880078000444481d041c04111408cc01c4003c000222240e820e02088a044e00e2001e0001111207410701044502240071000f0000888903a0838082228111804000020000444481d0419dc11d4088c01c4003c000222240e820cee08ea04460082001e0001111207410677044502230071000f,0x888903a2822081398111803880078000444481d14100409cc088c01c4003c000222240e8a080204c6044600e2001e0001111207450401024102230071000f0000888903a183a082228111803880078000444481d081d041114088c01c4003c000222240e840e04088a044600e2001e0001111207410730044502230071000f0000888903a0839183808333803880078000444481d041c8c199c111401c4003c000222240e820e460cce00e20082001e0001111207410723044502730071000f0000888903a0839182228131803880078000444481d041c8c111408c001c4003c000222240e820e46088a044600e2001e0001111207410721044502230071000f,0x888903a2833383308111803880078000444481d14199c180401c40084003c000222240e8a0cc6088a044600e2001e0001111207450663044102230071000f0000888903a2833082228111803880078000444481d14188c1804111401c4003c000222240e8a0c4608e2044600e2001e0001111207450623040102730071000f0000888903a2831181118040003880078000444481d14188c088c01c40104003c000222240e8a0c020446010000e2001e0001111207450601022300710061000f0000888903a2830081118038802080078000444481d1415c41114088c01c4003c000222240e8a0aa2088a044600e2001e0001111207450471027302230071000f,0x888903a28380823a8139811800078000444481d141c0411d408cc01c4003c000222240e8a0e0208ea044e00e2001e0001111207450701047502240071000f0000888903a28380823a8111803080078000444481d141c04111409cc00c0003c000222240e8a0e02088a04e60046001e0001111207450701044502730021000f0000888903a2838082208111803880078000444481d1419cc188c111401c4003c000222240e8a0ce60c46080200e2001e0001111207450673047102230071000f0000888903a2833982228111803880078000444481d1419cc1004088c01c4003c000222240e8a0ce604e6044600e2001e0001111207450671044502230071000f,0x888903a28380833b8111803080078000444481d141c0419dc01c40084003c000222240e8a0e020ce60c4600e2001e000111120745070106700223007100060000888903a2838083340112003880078000444481d141c04199c188c01c4003c000222240e8a0e020cce064600e2001e0001111207450701066702330071000f0000888903a2838083338118003880030000444481d141c04199c089c01c4003c000222240e8a0e020cce044800e2001e000111120745070106670223007100070000888903a2838083338038801800078000444481d141c04199c01c4008c003c000222240e8a0e020cce00e20042001e0001111207450701062300710041000f,0x888903a2839182228138803880078000444481d141c8c1114098c01c4003c000222240e8a0e46088a048200e2001e0001111207450723044502330071000f0000888903a2839182228113803880078000444481d141c8c1114089001c4003c000222240e8a0e46088a044600e2001e0001111207450723044102230071000f0000888903a2839182028111803880078000444481d141c8c100409cc01c4003c000222240e8a0e420cce00e20042001e0001111207450721046502230071000f0000888903a2839082228139803880078000444481d141c84111409cc0084003c000222240e8a0e020cee046600e2001e0001111207450701067702300071000f,0x888903a2839183338118003880078000444481d141c8c199c020001c4003c000222240e8a0e460cce00e200c2001e0001111207450723066700710041000f0000888903a2839183338038801080078000444481d141c8c188c111401c4003c000222240e8a0e460c02088a00e2001e0001111207450723047502730071000f0000888903a28391823a8118003880078000444481d141c8c11c4088c01c4003c000222240e8a0e4608ca044600e2001e0001111207450723045502230071000f0000888903a2839182238111803880078000444481d141c8c1118088c01c4003c000222240e8a0e46088a04e60100001e0001111207450723044502730021000f,0x888903a283a0823a8111803880078000444481d141d041140088c01c4003c000222240e8a0e82088a044600e2001e0001111207450741044102230071000f0000888903a2839982228119803880078000444481d141ccc1114088c01c4003c000222240e8a0e600e460cce00e2001e0001111207450724044502240071000f0000888903a2839202228111803880078000444481d141c8c1c0419dc01c4003c000222240e8a0e460e020cce00e2001e0001111207450723070106450071000f0000888903a28391833b8139803880078000444481d141c8c199c188c01c4003c000222240e8a0e460cce0c0200e2001e0001111207450723066702730071000f,0x888903b183a082228118003880078000444481d8c1d041114088c01c4003c000222240ec20e8a088a044600e2001e0001111207610741044502230071000f0000888903aa83a882228111803880078000444481d541ccc1114088c01c4003c000222240eaa0e46088a044600e2001e0001111207510745044502230071000f0000888903a883a082228111803880078000444481d441c8c1114088c01c4003c000222240ea20cce088a044600e2001e0001111207500741047502230071000f0000888903a803a082228111803880078000444481d181c901114088c01c4003c000222240e8c0e46088c044600e2001e0001111207460723044502230071000f,0x888903b8822281118100804000020000444481dc01d041114088c01c4003c000222240ece0e8a08e2044600e2001e0001111207670745044102230071000f0000888903b383a082228111803880078000444481d9c1c8c1c04191401c4003c000222240ece0e460c02088a00e2001e0001111207670701044502730021000f0000888903b3838082208111803880078000444481d9c188c1804111401c4003c000222240ece0c02088a046000e2001e0001111207670601044500710021000f0000888903b3830081118038802080078000444481d941c04111409cc0084003c000222240ec60e8a088a044600e2001e0001111207630741047502230071000f,0x888903b8838082208111804000020000444481dc419d41914088c01c4003c000222240ee20cce0c8a044600e2001e0001111207710650064502230071000f0000888903b8832802228111803880078000444481dc4191c1114088c01c4003c000222240ee20c8a0c82044600e2001e0001111207710645047502230071000f0000888903b8832282228111803880078000444481dc419141104088c01c4003c000222240ee20c8a0802044600e2001e000111120771064502230071001000040000888903b8832082228111803880078000444481dc4188c1804111401c4003c000222240ee20c0e088a044600e2001e0001111207710601044502230061000f,0x888903b8838082228139801180078000444481dc41c041114098c0084003c000222240ee20e02088a046000e2000c0001111207710701044502280071000f0000888903b8838082228113804000078000444481dc41c041114089c02000010000222240ee20e02088a044e00ea001e0001111207710701044502270071000f0000888903b8838082228111804000030000444481dc41c041114088c02000014000222240ee20e02088a044601000008000111120771070104450223007100070000888903b8838082228111802000078000444481dc41c041114088c00c00010000222240ee20e02088a0446004a001e0001111207710701044102270071000f,0x888903b8838282228111804000020000444481dc41c141114088c01c4003c000222240ee20e020cce088a0060001e0001111207710701066704450023000f0000888903b8838083338222801080078000444481dc41c04199c11040084003c000222240ee20e020cce00820042001e0001111207710701066304450021000f0000888903b8838083138222803880078000444481dc41c0412001140088c0010000222240ee20e020900088a04460008000111120771070104750445023000020000888903b8838082280113803880078000444481dc41c041140088c02000010000222240ee20e02088a05000046001e0001111207710701044502730030000f,0x888903b883a282228111801180078000444481dc41d0411d4088c01c4003c000222240ee20e82088a044600e2001e0001111207710723070106450071000f0000888903b8839183228222803880078000444481dc41c8c1804111401c4003c000222240ee20e46088a042000e2001e0001111207710710064702230071000f0000888903b8838803228111803880078000444481dc41c40189c111401c4003c000222240ee20e20088a04e60042001e0001111207710710044502270071000f0000888903b8838802228111804000020000444481dc41c1c1114088c01c4003c000222240ee20e0c088a044600e2001e0001111207710705044502270071000f,0x888903b883a283328111803880078000444481dc41d14198c088c01c4003c000222240ee20e8a0c8a044600e2001e0001111207710745062304450071000f0000888903b883a282328111803880078000444481dc41d141154088c01c4003c000222240ee20e8a088e044600e2001e0001111207710745044602230071000f0000888903b883a282228139801080078000444481dc41d14111408cc01c4003c000222240ee20e8a088a044e00e2001e0001111207710745044502240071000f0000888903b883a282228111804000020000444481dc41d141114088c01c4003c000222240ee20e8a088a044600c2001e0001111207710745044502230030000f,0x888903b9832282228111803880078000444481dc81d181114088c01c4003c000222240ee40e8a088a044600e2001e0001111207710755044502230071000f0000888903b883a803338111803880078000444481dc41d4011d4088c01c4003c000222240ee20ea0088a044600e2001e0001111207710747044702230071000f0000888903b883a382228111803880078000444481dc41d181118088c01c4003c000222240ee20e8c088a044600e2001e0001111207710745072306670071000f0000888903b883a283338222801080078000444481dc41d14199c08c001c4003c000222240ee20e8a0cce044600c2001e0001111207710745066700710021000f,0x888903b983a283338111803880078000444481dcc1d1411d4088c01c4003c000222240ee60e8a088a04e60042001e0001111207730745044502300071000f0000888903b983a282228111803880078000444481dcc1d041114088c01c4003c000222240ee60e460e020c8a00e2001e0001111207730723064504450071000f0000888903b9839183008222803880078000444481dcc1c141114088c01c4003c000222240ee60e020cee088a0042001e0001111207730701066704450021000f0000888903b9838082228139801800078000444481dcc1c04111409cc008c003c000222240ee60e02088a044e00e2001e00011112077307010445022300800004,0x888a0380823a82228139811180078000444481e001dc41914088c01c4003c000222240f000e82088a044600e2001e0001111207800701044502730023000f0000888903bb838082228139801080078000444481ddc1c041104088c01c4003c000222240eea0ee20c8a044600e2001e0001111207750745047102230071000f0000888903ba83a282208111803880078000444481dd41d0411d4088c01c4003c000222240eea0e82088a044600e2001e0001111207750741044102230071000f0000888903ba838082208111803880078000444481dcc1dc41914088c01c4003c000222240ee60e8a0e460cce00e2001e0001111207730745067702230071000f,0x888b0380822281138100803880078000444581c041114088c081401c4003c0002222c0e02088a0446040200e2001e0001111607010445022301710071000f0000888b0380822281118040003880110000444581c041114088c01c4008c003c000222280ee20e8a088a044600e2001e0001111407710701047504450223000f0000888a03a2839182228111803880078000444501d141c04199c088c01c4003c000222280e8a0e0208ea044600e2001e0001111407410701044502230071000f0000888a0391838083338222803880078000444501c8c1c04111409cc01c4003c000222280e020cce088a00e20042001e0001111407010645044502230071000f,0x888b0380823a82228139811180078000444581c041140088c080401c4003c0002222c0e02088a0646044600e2001e000111160701044502800223008000700000888b0380822281398118003880078000444581c04111409cc089c01c4003c0002222c0e02088a04e60446010000e00001111607010445027302230080000f0000888b0380822281398111804000020000444581c04111409cc088c01d4003c0002222c0e02088a04e6044600e2001e0001111607010445027302230021000f0000888b0380822281388111803880078000444581c041114098c088c01c4003c0002222c0e02088a04600446010000e000011116070104450227022300800070,0x888b0391838082280111803880078000444581c8c1c04111409cc01c4003c0002222c0e460e02088a046000e2001e0001111607230701044502270071000f0000888b0391838082228111804000380000444581c8c1c041114088c01c4003c0002222c0e460e02088a040200e2001e0001111607230445022302010071000f0000888b0388038082228111804000380000444581c141c041114088c020001c00002222c0e020cce088a0446010000e00001111607010667022300710041000f0000888b0380832282228111803880078000444581c041914088c080401c4003c0002222c0e020c8a044600e2002000080001111607010601044502230071000f,0x888b03b8838082228111804000078000444581dc41c041114088c020000100002222c0ee20e02088a044600ea001e0001111607710701044502230071000f0000888b03b8838082228111801080078000444581dc41c041104088c01c4003c0002222c0ee2088a0446040200e2001e0001111607450723044502230071000f0000888b03a2838083338111803880078000444581d141c0411d4088c01c4003c0002222c0e8a0e02088a0446010000e00001111607410701044502230071000f0000888b0393838082228113803880078000444581c9c1c041114088c01c4003c0002222c0e460e0a088a044600e2001e0001111607230701066704450071000f,0x888c0380833382228111804000380000444601c04199c111401c40084003c000222300e020cce044600e20082001e0001111807010601044502230071000f0000888c0380822281398111803880078000444601c041114088c080401c4003c000222300e02088a044600e20042001e000111160780070104450223008000700000888b03b9838082228111803880078000444581dc41d141114088c01c4003c0002222c0ee20e20088a044600e2001e0001111607710705044502230071000f0000888b03b88380823a8222811180078000444581dc41c041140088c01c4003c0002222c0ee20e02088a044e00e2001e00011116077107010445022300800070,0x889003a2838082228111803900380000444801c8c1c04199c111401c40004000222400e460e02088c088a044600e000011120072307010445027300710001000088900391838082228111803900380000444801c8c1c041114088c01c40014000222400e040e02088a044600e2008000011120070106670445022300720070000088900380832282228111803880008000444801c041118111409cc088c01c0000222400e02088a04e6044600e2000a000111200701044502230201007100050000888c03b8838082228111803880078000444601d141c04199c088c01c4003c000222300e460e020cce088a00e2001e0001111807230701044502230071000f,0x88990380833382228038800800030000444c81c04199c111401c400400008000222640e020c8a088a044600e2001e0001113207010545044502230071000f000088990380823a82228139811180078000444c81c041194111409cc088c003c000222640e02088e088a044600e2001e00011132070104450273022300100004000088990380822281138111803880078000444c81c041114088c05c401c4003c000222640e02088a0446026200e2001e000111320701044502230071001000060000889003b883a282228111803880008000444801dc41c0411181114088c01c0000222400ee20e02088a044600e2000a00011120074507230445022300710001,0x88990382838082228111803880078000444c81c0419dc199c111401c4003c000222640e020cee088a04e60446001e0001113207010677044502730071000f000088990380833b82228139801080078000444c81c0419dc1114088c01c4003c000222640e020ce00cce088a00e2001e0001113207010667060104450071000f000088990380833382280111803880078000444c81c04199c111409cc088c003c000222640e020cce088a04e600e2001e0001113207010667044502730021000f000088990380833382228118003880078000444c81c04199c1114088c01c400bc000222640e020cce088a044600e2001e0001113207010667044502010071000f,0x889903a2838082328111803880078000444c81d141c041140088c01c4003c000222640e8a0e02088a04e60446001e0001113207450701044502730071000f0000889903a2838082228139801080078000444c81d141c041114088c01c400bc000222640e8a0e02088a044600e2001e0001113207410701044502230071000f000088990398838082228111803880078000444c81c8c1c04199c111401c4003c000222640e460e02088a04e600e2001e0001113207210701066704450071000f000088990390838082228139803880078000444c81c441c041114088c01c4003c000222640e200e020cce088a00e2001e0001113207100701044502730071000f,0x889903b8838082228139801080078000444c81dc41c041114088c04c4003c000222640ee20e02088a04460100001e0001113207710701044502230071000f0000889903b8838082228111802080078000444c81dc41c041114088c00c4003c000222640ee20e02088a0446002000080001113207670701066704450071000f0000889903b3838082228111803880078000444c81d941c041114088c01c4003c000222640e8a0e46088a044600e2001e0001113207450721044502230071000f0000889903a2838083338222803880078000444c81d141c04199c088c01c4003c000222640e8a0e020cce00e20042001e0001113207450701047502230071000f,0x889903b9838082228139803880078000444c81dcc1c04111409cc0084003c000222640ee60e02088a044600e2001e0001113207710745070104450223000f0000889903b883a282228111803880078000444c81dc41d141114088c0084003c000222640ee20e20088a044600e2001e0001113207710701066704450223000f0000889903b8838083338222803880078000444c81dc41c04199c11140084003c000222640ee20e0208ea088a0446001e0001113207710701046504450223000f0000889903b8838082280222811180078000444c81dc41c0411141104088c003c000222640ee20e02088a04e60446001e0001113207710701044502730071000f,0x889a03a2838082228111803880078000444d01c04199c1114088c01c4003c000222680e020cce088a010000e2001e0001113407010667044500710023000f0000889a0380823a82228111803880078000444d01c04119c1114088c01c4003c000222680e0208a0088a044600e2001e000111340701044502230080007100040000889a0380822281118038802280078000444d01c041114088c01c400400010000222640f000ee20e02088a0446001e0001113207800701044502230071000f0000889903ba83b883808222811180078000444c81dd41c041114088c01c4003c000222640ee60ee20e02088a0446001e0001113207730701044502730223000f,0x88b90398838082228111803880078000445c81c8c1c041114088c01c4007c000222e40e220e020cce088a0446001e0001117207110701044502730223000f000088b90388838082228111802080078000445c81c44199c1114088c01c4003c000222e40e020cee088a046600e2001e0001117207010667044502330071000f000088b903808333822281118038800f8000445c81c0411140ccc088c01c4003c000222e40e02088a0662044600e2001e0001115211120723070106670071000f0000889b0380822281180111803880078000444d01e001c041114088c01c4003c000222680ee20e02088a04460100001e0001113407710701044502230071000f,0x88bb088b038082228139811180078000445c844c81dc41c041114088c003c000222e422400ee20e8a088a0446001e00011172112007230701044502300070000088b90890038083338222811800380000445c844581dc41c041114088c003c000222e4222c0e02088a04e60446001e0001117211120745072306670071000f000088b90889039183808322803880078000445c844481c8c1914111401c4003c000222e422240e460c02088a00e2001e0001117207710701044503330223000f000088b903b8838082228198811180078000445c81ccc1c441114088c01c4003c000222e40e660e02088a046600e2001e0001117207330701044502230071000f,0x899a03808222811800b880388007800044cd01c041114088c060005c4003c000226680e02088a0446030000e2001e0001133407010445022301720071000f0000899a03808222811180b880988007800044cd01c041114088c05c401c4003c000226680e02088a044602e20082001e000113340701044502230171001000040000899a03808222811180a080388007800044cd01c041114088c04c401c4003c000226680e02088a04460220010000e0000113340701044502230110007100400000899a038082228111808800388002000044cd01c041114088c041401c4003c000226680e02088a040202e200e2001e0001133211720771070104450223000f,0x899a038082a30222811180388007800044cd01c04151411d4088c01c4003c000226680e020a8a08a0044600e2001e0001133407010545044502730071000f0000899a038082a28222811800388007800044cd01c0415141114088c05c4003c000226680e020a8a088a044600e2001e0001133407010545044502010071000f0000899a038082830222811180388007800044cd01c041404111409cc01c4003c000226680e0208ea088a044602e2001e0001133407010450044502230171000f0000899a0380822281b9811180b88007800044cd01c04111409cc088c05c4003c000226680e02088a04e602e200e2001e0001133407010445027301100071000f,0x899a088903808222813980388003800044cd044481c041114081401c4003c0002266822240e02088a040200e2000e0001133407710701044502230171000f0000899a03a283808222811180b88007800044cd01d1414041114088c01c4003c000226680e020cce0a8a088a00e2001e0001133407010667050104450071000f0000899a038083338222811180b88007800044cd01c04199c111405c401c4003c000226680e020cce088a022000e2001e0001133407010575044502230171000f0000899a038082ba8222811180388007800044cd01c0415c41114088c01c4003c000226680e020aaa088a044600e2001e0001133407010551044502230071000f,0x899a088903918322822280388007800044cd044481c0419dc11d40104003c0002266822240e020cea0c8a00e2001e0001133411120701067304450071000f0000899a088903808338822280388007800044cd044481c04199c191401c4003c0002266822240e020cce0a8a00e2001e0001133411120701066704750041000f0000899a088903808331822280388007800044cd044481c041984111401c4003c0002266822240e020ca00c8a00e2001e0001133411120701064504750071000f0000899a088903808322822280388007800044cd044481c04191401c4004000100002266822240e02088a04e6010000080001133411120701044502730075000f,0x899a089003808228022281398038000044cd044581c04111409cc01c4003c00022668222c0e02088a040200e2001e0001133411120771074506670071000f0000899a088903b88380832280388007800044cd044481dc41914111401c4003c0002266822240ee20c02088a00e2001e0001133411120767060104450071000f0000899a088903a28391833380388007800044cd044481d141c0419dc01c4003c0002266822240e8a0e020cce00e2001e0001133411120745070106450071000f0000899a088903a28300822280388007800044cd044481d14100409cc01c4003c0002266822240e820e020cce00e2001e0001133411120741066704450071000f,0x899a08b90380823a822281398007800044cd045c81c0411d411140804003c0002266822e40e0208e2088a0446001e0001133411720701044503710223000f0000899a08b903808222811380388007800044cd045c81c041114088c05c4003c0002266822e40e02088a044600e2000e0001133411520701066704450071000f0000899a089903808333822280388007800044cd044801dc41c04111408c001c00002266822400e8a0e020cce00e2001e000113341120071007010667044500700000899a089003880380822281398038000044cd044801c04199c1114020001c00002266822400e020c8a088a00e2001e0001133411200701047504450273000f,0x899a08b903b98380822281118007800044cd045c81dc41d141114088c003c0002266822e40ee20e020cce088a001e0001133411720771070104450273000f0000899a08b903b88380822281180007800044cd045c81dc41c0411140884003c0002266822e40ee20e02088a0402001e0001133411720745070106670071000f0000899a08b903a28380822281398007800044cd045c81c0419dc111409cc003c0002266822e40e020cee088a00e2001e0001133411720701066704450273000f0000899a08b903808333822280388007800044cd045c81c041914111401c4003c0002266822e40e020c46088a00e2001e0001133411720701060104450071000f,0x8aab0889038083338038801180078000455581dc41c041114088c048001c000022aac0e02088a0666044600e2001e0001137413340701044502230171000f000089a008b903b88380822281118007800044ce045d81c041114088c01c4003c0002267022e40e02088a044e00e2001e0001133811720701044502230071000f0000899c088b03808222813980388007800044ce044581c041114088c020001c000022670222c0e02088a040200e2001e0001133811120701044502730071000f0000899a08c003808333822280388007800044cd045d81c041114088c01c4003c0002266822e40eea0e02088a0446001e0001133411720773070104450273000f,0x8aab099a038082208111803880078000455584cd014041114080401c4003c00022aac26240e020c8a044600e2001e0001155611340701044502230071000f00008aab089903b8838082228111800780004555844c81c04199c088c01c4003c00022aac22640e02088a04e60446001e0001155611200701066702230080007000008aab08900380832281118038800780004555844801c04111409cc08c001c000022aac22240ee20c8a044600e2001e0001155611120723070106670071000f00008aab08890391838083228038800780004555844481c8c199c180401c4003c00022aac22240e460c02088a00e2001e0001155611120701066703230071000f,0x8aab099a038083228111803880078000455584cd01c041914080401c4003c00022aac26680e020c02088a00e2001e0001155613340701057104450223000f00008aab099a0380823a8222813980078000455584cd01c04114009cc01c4003c00022aac26680e0208a0040200e2001e0001155613340701044502730080000f00008aab099a038082228139803880078000455584cd01c04111409cc00c4003c00022aac26680e02088a04e200e2001e0001155613340701044502630071000f00008aab099a03808222811180b880078000455584cd01c041114088c01c400fc00022aac26680e02088a044600e2005e0001155613340701044502010071000f,0x8abb0890038082228139811180078000455d844801c04111408c0088c01c000022aec22240e020cce044600a2001e0001157213340701047104450223000f00008aab099a08b903808333803880078000455584cd044481c04191401c4003c00022aac26680ee20e020cce00e2001e0001155613340771044502010071000f00008aab099a03a882228111803880078000455584cd01d141c04199c01c4003c00022aac26680e82088a044600e2001e0001155613340723044502010071000f00008aab099a038083338280803880078000455584cd01c04199c01c40144003c00022aac26680e020cce00e20082001e0001155613340701064504450071000f,0x8b89038082228111808800388020000045c48199c1114088c05c401c4003c00022af022680e02088a044600e2001e0001157615561334070106670071000f00008abb099a03b883808222811180078000455d84cd01c0419dc111401c4003c00022aec26680e020cce088a00e2001e0001157613340701047504450273000f00008abb099a038082280111803880078000455d84cd01c04111409cc088c003c00022aec26680e02088a04e600e2001e0001157613340701044502300071000f00008abb099a038082228111803880078000455d84cd01c041114080401c4003c00022aec22640ee20e02088a0446001e0001157611320701044502730223000f,0x8b89088903938222811180388007800045c4844481c8c199c111401c4003c00022e2422240e460cce00e20082001e0001171211120723064504450071000f00008b89088903918222813180388007800045c4844481c8c1114089c01c4003c00022e2422240cce088a064600e2001e0001171211120575044502230071000f00008b8908890222811180b880208007800045c4844481114088c050401c4003c00022e240e020cce088a044602e2001e0001171207010667044502230110007000008b89038082228139811180b88007800045c481c04111409cc088c044001c000022e240e02088a044602e20082001e0001171207010445022301410071000f,0x8b89089003a28222811801118038000045c4844801d141114088c020001c000022e2422400e82088a044600e2001e0001171211200723044502230080007000008b89089003808333822281180038000045c4844801c04111409cc08c001c000022e2422400e02088a0446010000800001171211160771044502230071000f00008b89088b03918222811180388007800045c4844581c041114088c020001c000022e2422240eea0882044600e2001e0001171211120771044502270071000f00008b89088903a28391833380388007800045c4844481d141104088c01c4003c00022e2422240e82088a044600e2001e0001171211120727044502270071000f,0x8b8908b903a28222813981118007800045c4845c81d041114088c01c4003c00022e2422e40e460cce088a00e2001e0001171211720723044502010071000f00008b8908b903828222811180388007800045c4845c81c0419dc1114088c003c00022e2422e40e020c8a044600e2001e0001171211720701044502730230000f00008b8908b903808222813881118007800045c4845c81c041114089c01c4003c00022e2422e40e02088a044600e2005e0001171211520741044502230071000f00008b89089903b88222811180388007800045c4844c81d141114088c01c4003c00022e2422640e020cce088a00e2001e00011712112007710445023002230070,0x8b9a088903a28391833380388007800045cd044481d141c04199c01c4003c00022e6822240e8a08ea044600e2001e0001173411120723064504450071000f00008b9a088903808339822280388007800045cd044481c041914111401c4003c00022e680e02088a044602e200e2001e0001171611160723044502230071000f00008b8b088903918222811180388007800045c48555844481c8c199c01c4003c00022e24266822e40ee2088a0446001e0001171213340545044502230071000f00008b89099a0222811180b880388007800045c4845c81dc41d141114088c003c00022e2422e40ee20cce088a0446001e0001171211720771044502230201000f,0x8bab088903808220811180388007800045d4844801d041114088c01c4003c00022ea422240ec6088a044600e2001e0001175211120750044502230071000f00008ba9088903a28222811180388007800045d4844481d041114088c01c4003c00022ea422240e46088a044600e2001e0001173417121172077104450223000f00008b9a0b890222811180b880388007800045cd045c81dcc1c041114088c003c00022e6822e40ee20e02088a0446001e0001173411720745044502230071000f00008b9a08b903918222810080388007800045cd045c81c04199c111401c4003c00022e6822e40e020c46088a00e2001e0001173411720701044502010071000f,0x8bb9088903a28333811180388007800045d585cd044481c04199c01c4003c00022eac2e2422e40ee2088a0446001e0001175617121112072306670071000f00008bab0aab099a0380833380388007800045d584cd044481c04199c01c4003c00022eac266822240e020c8a00e2001e0001175613340501044502230071000f00008bab089003808322811180388007800045d5844801c04111408c0088c01c000022eac22240ee20c8a044600e2001e0001175611120745044102230071000f00008bab088903918380833380388007800045d5844481c8c1c04191401c4003c00022eac22240e46088a04e600e2001e0001175611120723044502230071000f,0x88890380822281918139803880080002444481c0411140c8c088c020001c4001222240e02088a0646044600ea00e2001f1112070104450273022301710010000488890380822281398111808800388002444481c04111409cc088c041401c4003e22240e02088a044e044602e200e2001f111207010441022302010071001000048889033383008222811180b880388007800045de04cd044481c04191401c4003c00022ef026680e02088a044602e2001e0001177811320701066704450071000f00008bbc089903808222811180388007800045de044481c8c1804111401c4003c00022ee422640ee20e02088a0446001e0001177211120771064502230071000f,0x88890380830081118038802080080002444481c0415d4111409cc088c01c4003e22240e020aea088a0460044600e2001f1112070105550445027302230071000f8889038082a302228139811180388007c44481c04151411d408c0088c01c4003e22240e020a8a088a064604e600e2001f1112070105450445027302300071000f8889038082a282228139811180388007c44481c0415141114098c088c01c4003e22240e020a0c088a04e6044600e2001f1112070104750445032302730071000f88890380823a82228191811800388007c44481c0411d411140c8c088c0104003e22240e0208a0088a064604e600e2001f1112070104450401024102230071000f,0x88890380832282008111803880208007c44481c04190411141104088c01c4003e22240e020c82088a044600e20082001f1112070106230601044500710041000f88890380831182228100803880208007c44481c04180411d41114088c0184003e22240e020c0208ea088a04460082001f1112070106010475022300710041000f88890380830082228220811180388007c44481c0418041114088c020001c4001a22240e020c02088a0446010000e200091112070106010445022300800041000f88890380830082228111803b80388007c44481c0418041114088c01d401c4003e22240e020c02088a044600e20082001f11120701060102230071004100100006,0x88890380833382228191804000388007c44481c04199c11140c8c01c40184003e22240e020cce088a064600e20082001f1112070106670445023001710071000f8889038083338222811180c000388007c44481c04199c1114088c05c801c4003e22240e020cce088a044602e200e2001f1112070106670445022301710061000f8889038083338222811180b880208007c44481c04199c1114088c058401c4003e22240e020cce088a0446028200e2001f1112070106450641044502230071000f88890380832283008111803880208007c44481c04191411c41114088c01c4003e22240e020c8a088a0882044600e2001f1112070106450445022301710071000f,0x88890380833383008118003880208007c44481c04199c1804088c02000104003e22240e020cce0c02044600e20082001f1112070106670601007100410021000f88890380833382ba8222811180388007c44481c04199c15c41114088c01c4003e22240e020cce0aa2088a044600e2001f1112070106670545022301710071000f88890380833382a28111804000388007c44481c04199c1514088c01c40184003e22240e020cce0a8a044600e20082001f1112070106670475044503230071000f8889038083338228011180b880388007c44481c04199c11140dcc0c8c01c4003e22240e020cce088a064604e600e2001f1112070106670445032301710071000f,0x88890382838082228139811800388007c44481c141c04111409cc089c01c4003e22240e0a0e02088a04e60446010000091112070507010445026302230071000f88890380833b8300823a811180208007c44481c0419dc1804111401c40084003e22240e020cee0c02044600e20082001f1112070106770575044502230071000f88890380833b823a8222819180388007c44481c0419dc11140c8c09cc01c4003e22240e020cee088a044602e200e2001f1112070106710645044502230071000f88890380833383208222811180388007c44481c04199c1904088c01c40104003e22240e020cce0c460c0200e20082001f1112070106670601047502230041000f,0x88890391822282008100803880208007c44481c841c0419dc111409cc01c4003e22240e420e020cce088a04e600e2001f1112071007010677047502230041000f888903880380833b8222813980108007c44481c401c04199c11d4088c0104003e22240e200e020cce0882044600e2001f1112071007010667022300710041000688890388038083138222813980388007c44481c401c04111409cc089c01c4003e22240e200e02088a04e60446010000091112071007010445027302230071000688890388033383008111803880208007c44481c4018041114088c01c40104003e22240e0e0e020cce044600e20082001f1112070507010667022300710041000f,0x88890391838082228111804000388002444481c8c1c041114088c02000104001222240e460e02088a044600ee00e2001f1112072307010445022300760071000f88890391838082228111803a80388007c44481c8c1c041114088c01d40104003e22240e460e02088a0402010000e200091112072307010441022300710010000488890391833b83008222813980388007c44481c8c19c4199c1804111401c4003e22240e460cce0c02088a04e600e2001f1112072306670601044500800071000f88890391833383008222803880308007c44481c8c199c1804111401c40104003e22240e460cce0c02044600e20082001f1112072306010445022300710041000f,0x88890391838082228139803a80080002444481c8c1c04111409cc01c40114003e22240e460e02088a04e600e20020000d1112072307010445027300710010000588890391838082228139803880080002444481c8c1c04111409c401c40040001222240e460e02088a04ce010000e2001f1112072307010445026300710010000488890391838082228118004000388002444481c8c1c04111408c001d401c4003e22240e460e02088a044e010000e2001f1112072307010445022700800071000488890391838082228113803a80388007c44481c8c1c041114089c01c40104003e22240e460e02088a0446010000e2000d11120723070104450223008000710005,0x88890391838082238222813980388007c44481c8c1c041118111409cc01c4003e22240e460e02088a0886044600e2001f1112072307010445044102730071000f88890391838082228220811800388007c44481c8c1c0411141104088c01c4003e22240e460e02088a080a04e600e2001f111207230701044502800080007100048889039183808222813b813980388007c44481c8c1c04111409dc01d401c4003e22240e460e02088a04e6044e00e2001f1112072307010445027302230080000488890391838082228139804000388002444481c8c1c04111409cc02000114003e22240e460e02088a04e60100002000091112072307010445027300750071000f,0x888903918380823a8222813980108007c44481c8c1c0411d4111409c401c4003e22240e460e0208ea088a04c600e2001f1112072307010475044502330071000f888903918380823a8222811380388007c44481c8c1c0411d41114089001c4003e22240e460e0208ea088a044600e2001f1112072307010475044502230061000f888903918380823a8220811180388007c44481c8c1c0411d4088c01c40114003e22240e460e0208ca088a04e600e2001f1112072307010455044502730071000f88890391838082280222813880388007c44481c8c1c0411401114098c01c4003e22240e460e0208a00446010000e200091112072307010450022300750071000f,0x88890391838083338038802080080002444481c8c1c04198c1114110401c4003e22240e460e020c8a088a04e600e2001f1112072307010645044502710071000f88890391838083228222804000388007c44481c8c1c041914111401c40104003e22240e460e020c46088a00e20082001f1112072307010601044500710041000f88890391838082a28222813980388007c44481c8c1c0411d4114009cc01c4003e22240e460e0208ea08a0046000e2001f1112072307010475044502800273000f888903918380823a8222814000388007c44481c8c1c0411d4111409cc08c0003e22240e460e0208ea088a04e60100001f1112072307010475044502730071000f,0x8889039183808333822280b880388007c44481c8c1c04199c1114020001c4003e22240e460e020cce088a010000e2000d1112072307010667044500800071000488890391838083338222804000308007c44481c8c1c04199c111402000104003e22240e460e020cce088a00ee00e2001f1112072307010667044500750071000f88890391838083338222803980388007c44481c8c1c04199c111401c801c4003e22240e460e020cce088a00e200c2001f1112072307010667044500710051000f88890391838083338222803880208007c44481c8c1c04199c1104088c01c4003e22240e460e020cce010000e2008a001f11120723070106670071004100100006,0x88890391838083388333822280388007c44481c8c1c0419c0199c01c40104003e22240e460e020ce0088a00e20082001f1112072307010667066304450071000f88890391838083338330822280388007c44481c8c1c04199c188c01c40104003e22240e460e020cce0c0200e20082001f1112072307010667047502230041000f8889039183808333823a803880208007c44481c8c1c04199c11c4111401c4003e22240e460e020cce088a088200e2001f1112072307010667044502730080000f88890391838083338222813980388007c44481c8c1c04199c111409cc0184003e22240e460e020cce088a04e200e2001f1112072307010667044502630071000f,0x88890391838282228111804000388007c44481c8c1c141114088c020001c4001222240e460e0a088a044600ea00e2001f1112072307050445022300710041000f888903918381023a8222811180388007c44481c8c1c0419dc199c01c40104003e22240e460e020cee08ea04460082001f1112072307010677047500710041000f888903918380833b8222813980400007c44481c8c1c0419dc111409cc01c4003e22240e460e020cee088a010000e2001f1112072307010677044500710061000f888903918380833b8222803880208007c44481c8c1c0419dc111401c40084003e22240e460e020cea088a04e200e2001f1112072307010673066704450071000f,0x88890393838082228139803880080002444481c9c1c041114089c020001c4003e22240e4e0e02088a044e010000e200091112072707010445022700750071000f88890393838082228113803880208007c44481c9c1c041114088c020001c4003e22240e4e0e02088a0446010000e200091112072707010445022300750071000f88890393838082228111803880208007c44481c901c0811d41114088c01c4003e22240e480e0208ea088a044800e2001f1112072407010475044502230071000f888903918388823a8222811180388007c44481c8c1c141c04111409cc01c4003e22240e460e0a08ea088a044600e2001f1112072307050445027302230071000f,0x888903a0838083228222811180388007c44481d04199c19041114088c01c4003e22240e820cce0c82044600e20082001f1112074106670601022300710041000f888903a0832082228111803880208007c44481d0418041114088c01c40104003e22240e660e2208ea088a044600e2001f1112073307010475044502330071000f888903998380823a8222811180388007c44481cc01c0419dc111409cc01c4003e22240e600e020cce088a04e600e2001f1112072707230701044502730071000f88890393838283808222813980388007c44481c9c1c0411d41114089c01c4003e22240e4e0e0208ea088a044600e2001f1112072707010445027302270071000f,0x888903a2820081118100803880208007c44481d041c8c1c04199c111401c4003e22240e820e460cce088a044600e2001f1112074107230667044500710041000f888903a08391823a8222811180388007c44481d041c8c11401114088c01c4003e22240e820e46088a0882044600e2001f1112074107230445040102230071000f888903a0839182228111803880080002444481d041c40199c1114088c01c4003e22240e820e020cee08ea04460082001f1112074107010667047502230041000f888903a0838083338222811800388007c44481d041c04199c1104088c01c4003e22240e820e020cce044600e20020000d11120741070106670223007100100004,0x888903a2838082228139804000118007c44481d141c04111409cc01c4008c003e22240e8a0e02088a04c6046000e2001f1112074507010445026302230071000f888903a2838082228121811180388007c44481d141c0411140904088c01c4003e22240e8a0e02088a044600e20068001f1112074507010441027302230071000f888903a2838082208118011180388007c44481d141c04101409cc088c01c4003e22240e8a0cce0c02044600e20082001f1112074506010445022300800071000f888903a2830082228111803880308007c44481d1418041114088c01c40104003e22240e8a088a08020482044600e2001f1112074504010273024102230071000f,0x888903a28380823a8131811180388007c44481d141c0411d4088c084001c4003e22240e8a0e0208ea044600e20046001f1112074507010450027302300071000f888903a2838082280131811180388007c44481d141c0411140c8c09cc01c4003e22240e8a0e02088a050000e20046001f1112074507010445027402240071000f888903a283808222813a011180388007c44481d141c04111409cc09040084003e22240e8a0e02088a04e6046600e2001f1112074507010445027302270071000f888903a2838082228139811200388007c44481d141c04111409cc088c0200001222240e8a0e02088a04e6044600e2001f1112074507010445027302230061000f,0x888903a2838083338111803900388007c44481d141c04199c088c01c40184003e22240e8a0e020cce044600e200a2001f1112074507010667022300710041000f888903a2838083338040003880118007c44481d141c04198c1114088c01c4003e22240e8a0e020cc60882044600e2001f1112074507010661044502230071000f888903a2838083228111804000388007c44481d141c041914088c01c40184003e22240e8a0e020c8a044600e20082001f1112074507010623044502730071000f888903a2838083118111803880208007c44481d141c041804088c01c40104003e22240e8a0e0208ea0500044600e2001f1112074507010475027302300071000f,0x888903a283808333823a811180208007c44481d141c04199c1104088c01c4003e22240e8a0e020cce04e6046000e2001f1112074507010667027302230061000f888903a2838083338139803880108007c44481d141c04199c098c088c01c4003e22240e8a0e020cce044602e200e2001f1112074507010667022301410071000f888903a2838083338111804000388007c44481d141c04199c088c020001c4001a22240e8a0e020cce0446010000e200091112074507010667022300800061000f888903a2838083338111804000208007c44481d141c04199c088c01dc01c4003e22240e8a0e020cce044600ea00e2001f1112074507010667022300730071000f,0x888903a2838182228139811180388007c44481d141c08111409cc088c01c4003e22240e8a0e020cee0cce00e20042001f1112074507010677047502300071000f888903a28380833b823a811180208007c44481d141c0419dc111409cc0084003e22240e8a0e020cee04e6046000e2001f1112074507010677027300710021000f888903a28380833b8111804000388007c44481d141c0419dc088c01c40184003e22240e8a0e020cee044600e20082001f1112074507010673062304450071000f888903a2838083398222811180388007c44481d141c0419c0088c01c40104003e22240e8a0e020cce08ea046000e2001f1112074507010667047502230061000f,0x888903a2839182228139803880108007c44481d141c8c1114098c088c01c4003e22240e8a0e46088a0482044600e2001f1112074507230445022301710071000f888903a283918222811180a080388007c44481d141c8c1114088c020001c4003e22240e8a0e46088a0446010000e200091112074507230445022300800041000f888903a2839182228111803a80388007c44481d141c8c1114088c01cc01c4003e22240e8a0e46088a044600e400e2001f1112074507230445022300710061000f888903a2839182228111803880288007c44481d141c8c1114088c01c40104003e22240e8a0e42088a04e6044600e2001f1112074507110445027302230071000f,0x888903a28391823a8222811180388007c44481d141c8c11d41084088c01c4003e22240e8a0e4608ea0802044600e2001f1112074507230475027302230071000f888903a28391823a8118011180388007c44481d141c8c11d4088c020001c4003e22240e8a0e4608ea044600e20082001f1112074507230475022300710021000f888903a28391823a8111803880080002444481d141c8c11d4088c01c40040000a22240e8a0e4608ea044600e2002000031112074507230471044502230071000f888903a2839182228220811180388007c44481d141c8c1114100409cc01c4003e22240e8a0e46088a04e6046000e2001f1112074507230445027302230071000f,0x888903a283918380823a811800388007c44481d141c8c1c04114009cc01c4003e22240e8a0e460e02088a04e60100001f1112074507230701044502730071000f888903a2839183808222813880388007c44481d141c8c1c041114098c01c4003e22240e8a0e460e02088a048200e2001f1112074507230701044102230071000f888903a28391833b823a811180388007c44481d141c8c199c11d4088c01c4003e22240e8a0e460cce0446010000e2001f1112074507230667022300710061000f888903a2839183338111803880208007c44481d141c8c120011d4088c01c4003e22240e8a0e460900088a044600e2001f1112074507230475045002230071000f,0x888903a283a083918222811180388007c44481d141d04199c1114088c01c4003e22240e8a0e820cce044600e20082001f1112074507410445027302230071000f888903a283a082228131811180388007c44481d141d0411140904088c01c4003e22240e8a0e82088a0460044600e2001f1112074507300723047502230071000f888903a2839803918222813980388007c44481d141c8c1c4011d4088c01c4003e22240e8a0e460e020cee04e600e2001f1112074507230701066702730071000f888903a2839183808333804000388007c44481d141c8c1c04199c01c40184003e22240e8a0e460e020cce00e20082001f1112074507230701047502730071000f,0x888903b183a282228131811180388007c44481d8c1d04199c1114088c01c4003e22240ec60e460e020cce088a00e2001f1112076307010667044502230071000f888903b083a283338222811180388007c44481d841d14199c088c01c40184003e22240ec20e460e020cce088a00e2001f1112076107100667044502230071000f888903b08380833b8222811180308007c44481d841c04199c111408c001c4003e22240ec20e020cce0882044600e2001f1112075007450723047502230071000f888903a803a083338222811180388007c44481d1c1c04111409cc088c01c4003e22240e8c0e04088a04e6044600e2001f1112074607010445027302230071000f,0x888903b3838083338038802080108007c44481d9c1c0419841114088c01c4003e22240ece0e020c02044600e20082001f1112076707010445032302730071000f888903b3838082228139811800388007c44481d9c1c04111409cc088c01c4003e22240ece0e02088a04e6044600c2001f1112076707010445027300710021000f888903b3838082228131811180388007c44481d9c1c0411140904088c01c4003e22240ece0cce0c02044600e20082001f1112076706010445022300800071000f888903b3830082228111803880308007c44481d9c18041114088c01c40104003e22240eca0e02088a04e6044600e2001f1112076307450723044502230071000f,0x888903b3839803808222813980388007c44481d9c1c8c1c04199c01c40104003e22240ece0e460e02088a04e60100001f1112076707230701044502730071000f888903b3839183808222813880388007c44481d9c1c8c1c041114098c01c4003e22240ece0e460e020882044600e2001f1112076707010677044500710021000f888903b38380833b8111803880208007c44481d9c1c0419c0088c01c40104003e22240ece0e020cce08ea04460082001f1112076707010667044102230071000f888903b3838083338118003880208007c44481d9c1c04199c088c02000104003e22240ece0e020cce044600e200a2001f1112076707010667022300710041000f,0x888903b8833383008220811180388007c44481dc4199c1804088c01c40104003e22240ee20c8a0c82088a044600e2001f1112077106450445044102230071000f888903b8832282228200811180388007c44481dc4190411141104088c01c4003e22240ee20c02088a0882044600e2001f1112077106010445022300710041000f888903b8830082228111803880080003444481dc418041114088c01c40040001222240ee208820446040200e2002000091112076707450723047502230071000f888903b383a282008139811180388007c44481d9c1d041c8c1114088c01c4003e22240ece0e820cce088a044600e2001f1112076707410667022300710041000f,0x888903b883808222813b811380388007c44481dc41c04111409dc088c01c4003e22240ee20e02088a04e6044e00e2001f11120771070104450273022300800004888903b8838082228133811180388007c44481dc41c04111408c0089c01c4003e22240ee20e02088a046004460100000911120771070104450230022300710006888903b8838082228113811180400002444481dc41c041114088c08840200001222240ee20e02088a044604020100000911120771070104450223008000230004888903b8833383118300822280388007c44481dc4199c1804111408c001c4003e22240ee20cce0c02088a044600c2001f1112077106670601044500710021000f,0x888903b8838083338220811180308007c44481dc41c04199c088c02000114003e22240ee20e020cce044600e2008a001f1112077107010665044502230071000f888903b8838083328222811180308007c44481dc41c0419941104088c01c4003e22240ee20e020ca0088a044600e2001f1112077107010647044502230071000f888903b8838083228222811180388007c44481dc41c0419141104088c01c4003e22240ee20e020c8a044600e2002000091112077107010475044502730230000f888903b88380823a8222811801118001444481dc41c0411d41114088c008c003e22240ee20e02088a088204460046001f11120771070104450280022300800004,0x888903b8838083338222811800400007c44481dc41c04199c111408c001c4003e22240ee20e020cce088a046000e2000d1112077107010667044502300061000f888903b8838083338222811380388007c44481dc41c04199c1114089001c4003e22240ee20e020cce088a04460100000d11120771070106670445022300800004888903b8838083338222811180388007c44481dc41c04199c1114088c01c4001e22240ee20e020cce088a044600c2001f1112077107010667044502210061000f888903b8838083338222804000118007c44481dc41c04199c111401c4008c003e22240ee20e020cce0882046000e2001f1112077107010667044102230071000f,0x888903b88380833b8222811980388007c44481dc41c0419dc111408c001c4003e22240ee20e020cee088a044600c2001f1112077107010677044102230071000f888903b8838083380222811180388003444481dc41c0419a01114089001c4003e22240ee20e020cce0cc2088a0042001f1112077107010667062304450071000f888903b883808333823a822281180007c44481dc41c04199c11d4088c0104003e22240ee20e020cce08a0046000e2001f1112077107010667045002230061000f888903b8838083338222819980388007c44481dc41c04199c11140c8c01c4003e22240ee20e020cce088a04e60042001f1112077107010667044502330071000f,0x888903b8838803338222811800388007c44481dc41c40199c1104088c01c4003e22240ee20e200cca088a044600e2001f1112077107100647044502230071000f888903b8838803228222811180388007c44481dc41c40189c1114088c01c4003e22240ee20e200c0e088a044600e2001f1112077107070667044502230071000f888903b8838283338222811180388007c44481dc41c14111409cc088c01c4003e22240ee20e0a088a0460044600e2001f1112077107030667044502230071000f888903b8838103338222811180388007c44481dc41c0419dc199c11140084003e22240ee20e020cee08ea088a0460001f1112077107010677047502230041000f,0x888903b8839383808222811380388007c44481dc41c8c1c40199c111401c4003e22240ee20e460e0a088a044600e2001f1112077107230701067704450071000f888903b8839183808333822280400007c44481dc41c8c1c04199c11140184003e22240ee20e460e020cca088a00e2001f1112077107230701064504450071000f888903b8839183808222811380388007c44481dc41c8c1c041114088c0200001222240ee20e460cce0c02088a00e2001f1112077107230645044502230071000f888903b8839182228100803880080002444481dc41c44199c1114088c01c4003e22240ee20e200cee088a044600e2001f1112077107100667045002230071000f,0x888903b883a283228222811180388007c44481dc41d14188c1114088c01c4003e22240ee20e8a08ea04e6044600e2001f1112077107450475023002230071000f888903b883a282228140011180388007c44481dc41d14111409cc08c001c4003e22240ee20e8a088a04c6044600e2001f1112077107450445024102230071000f888903b883a282228118011180388007c44481dc41d141114088c084001c4003e22240ee20e8a088a044601000046001f1112077107450445022300710023000f888903b883a083338222811180388007c44481dc41d04199c1104088c01c4003e22240ee20e820cc6088a044600e2001f1112077107270705044502230071000f,0x888903b883a283338222811800388007c44481dc41d14199c1104088c01c4003e22240ee20e8a0cce0802044600e2001f1112077107450667027302230071000f888903b883a283338118011180388007c44481dc41d14199c088c020001c4003e22240ee20e8a0cce044600e200c2001f1112077107450667022300710041000f888903b883a283338111803880108007c44481dc41d14199c088c01c40040001a22240ee20e8a0cce044600e20020000911120771074506670223007100100002888903b883a283338111803880080000c44481dc41d1419941114088c01c4003e22240ee20e8a0cc6088a044600e2001f1112077107450661044502230071000f,0x888903b883a283918380833380388007c44481dc41d141c8c199c111401c4003e22240ee20e8a0e46088a04e600e2001f1112077107450723044502300071000f888903b883a283918222811180388007c44481dc41d141c40199c088c01c4003e22240ee20e8a0e020cce044600c2001f1112077107450677066702230071000f888903b883a2833b823a811180388007c44481dc41d1419dc1114088c01c4003e22240ee20e8a0ce00cce044600e2001f1112077107450670044502230071000f888903b883a283338330811180388007c44481dc41d14199c1914088c01c4003e22240ee20e8a0cce08ea044600e2001f1112077107450667045002230071000f,0x888903b9838083228222811180388007c44481dcc1c0411d4111409cc08c0003e22240ee60e0208ea088a04e60042001f1112077307010465044502730021000f888903b9838082228220813980108007c44481dcc1c04111409dc088c01c4003e22240ee60e02088a04e6044e00e2001f11120773070104450273022300800004888903b9838082228139801080080002444481dc81c08199c1114088c01c4003e22240ee40e020cce088a044600e2001f1112077107670745066702230071000f888903b883a803a28333811180388007c44481dc41d4019c01114088c01c4003e22240ee20ea00cce08a0044600e2001f1112077107500667044502230071000f,0x888903b9839183228222811180388007c44481dcc1c8c1114080401c40040001222240ee60e0a088a04e6044600e2001f1112077307010677044502730021000f888903b98380833b8222811800388007c44481dcc1c0419dc1114088c01c4003e22240ee60e020cee088a00e20042001f1112077307010677044102230071000f888903b9838083338311822280388007c44481dcc1c04199c111409cc0084003e22240ee60e020cce088a046000e2001f1112077307010667044502230071000f888903b9838083338222811180308007c44481dcc1c04199c111401c40084003e22240ee60e020cce0882044600e2001f1112077307010665044502230071000f,0x888903b983a282228139811800388007c44481dcc1d14111409cc088c01c4003e22240ee60e8a088a04e600e20042001f1112077307450445024102230071000f888903b983a282228118011180388007c44481dcc1d141114088c01c40084003e22240ee60e600e020cce088a00e2001f1112077307230705044502230071000f888903b983918380833b822280388007c44481dcc1c8c1c04199c11140200003e22240ee60e460e020cce088a00e2001f1112077307230701066704450061000f888903b9839183808322822280388007c44481dcc1c8c1c041114089c01c4003e22240ee60e460e02088a0446010000091112077307230667060104450071000f,0x888903ba838082228111803880118007c44481dd41c04110409cc088c01c4003e22240eea0e0208820460044600e2001f1112077307710645044502230071000f888903b983a283980222811180388007c44481dcc1d141c8c1c04199c01c4003e22240ee60e8a0e460cce088a00e2001f1112077307450723044502730071000f888903b983a283918222811800388007c44481dcc1d141c8c1114088c01c4003e22240ee60e8a0cee088a044600e2001f1112077307450677027302230071000f888903b983a283338222811180388007c44481dcc1d14199c09cc088c01c4003e22240ee60e8a08ea04e6044600e2001f1112077307450445028002230071000f,0x888903bb838082228111803880108007c44481ddc1c04110409cc088c01c4003e22240eea0ee20e02088a04460046001f1112077507710645044502230071000f888903ba83b882228111810800388007c44481dd41c8c1c04111409cc01c4003e22240eea0e460e020882044600e2001f1112077507010677047502230041000f888903ba8380833b8111803880208007c44481dd41c04199c11d4088c0104003e22240eea0e020cce0882044600e2001f1112077507010667022300710041000f888903ba838083318222811180388007c44481dd41c04198c1104088c01c4003e22240eea0e02088a04e6046000e2001f1112077507010445026302230071000f,0x888903bb83a282008139811180388007c44481ddc1c8c1c04111409cc01c4003e22240eee0e460e020882044600e2001f1112077707010677047502230041000f888903bb8380833b8222813980108007c44481ddc1c0419dc111401c40084003e22240eee0e020cee044600e20082001f1112077707010667044500710021000f888903bb838083338220811180388007c44481ddc1c04199c088c01c40104003e22240eee0e020cc2088a044600e2001f1112077707010445042102230071000f888903bb838082228139811800388007c44481ddc1c04111409cc088c01c4003e22240eee0e02088a04e600e20042001f1112077707010445024102230071000f,0x888b0391838082228111803880208007c44581c401c04111409cc088c01c4003e222c0e0a0e02088a04e6044600e2001f1114077107010667044502230071000f888a03a2838082228139811180388007c44501c8c1c0411d41114088c01c4003e22240f000ee20e8a0cce044600e2001f1112078007710645044502230071000f888903c0038083338222803880118007c44481e001c04199c1104088c01c4003e22240f000e02088a04e604460100000911120780070104450223007100230004888903bb83b883a28333811180388007c44481ddc1dc41c04199c11140084003e22240eee0e8a0e4608ea044600e2001f1112077707450701044502730021000f,0x888b03b9839183808222811180388007c44581dcc1c04111409cc088c01c4003e222c0ee20e460e02088a044600e2001f1116077107010667044502230071000f888b03b8838082228139811180388007c44581dc41c04111408c0088c01c4003e222c0ee20e02088a044e044600e2001f1116077107010445022302210071000f888b03b8838082228111810080388007c44581d141c04111409cc088c01c4003e222c0e460e0208ea088a044600e2001f1116072307010445027302230071000f888b0391838082228139803880080002444581c8c1c041114088c020001c4003e222c0e460e02088a0446010000e200091116072307010445022300750071000f,0x88b90889039183808222811180400002445c844481c8c199c1804111401c4003e22e422240e020cce088a064600e2001f1172071107010667044502230071000f88a90889039183808333822280388007c44d01d141c041114088c020001c4003e22640ee20e020cce088a044600e2001f1132074507010445027302230071000f889903918380823a8222811180388007c448044481dc41d14199c088c01c4003e224022240e8a0e4608ea044600e2001f11200771070106670445022300710001889003a2838082228139811180388000c44801c8c1c0411d41114088c01c4000622300ee20e020cce088a044600e2001f1116111207230701044502730071000f,0x88b9089003a283918222811180388007c45c844801d141c04199c088c01c4003e22e422400e8a0e02088a04e60446001f1172112007450701044502300223007088b90890039183808333822280388007c45c844581c8c1c041114088c01c4003e22e422240ee20e020cce088a0460001f1172111207450723070106670071000f88b9088903a283808222813981180007c45c844481c9c1c041114089c01c4003e22e422240e460e020cee088a00e2001f1172111207230701066704450080000f88b90889039183808333822280388007c45c844481c8c1c041914111401c4003e22e422240e460e0208ea088a0460001f1172111207230701044502270071000f,0x899a038082ba823a8222811180388007c4cd01c0415d41114088c05c401c4003e26680e020a8a08ea088a044600e2001f1334070105450445027302230071000f899a038082a28222811180b880388007c4cd01c0415141114088c020001c4003e26680e020a8a088a044600e20082001f1334070105450445022300710031000f899a03808280823a8222811180388007c4cd01c0411d41114088c05c401c4003e26680e0208ea088a0446022000e2001f1334070104500445022301710071000f899a038082228139808080388008000244cd01c041114088c05c401c40040001226680e02088a04460202010000e200091172112007710701066704450223000f,0x899a088903a283808222813180388007c4cd044481d141c041114090401c4003e266822240e820e020cce088a00e2001f1334111207050701044502730071000f899a0889038083338300803880208007c4cd044481c04199c11140dc401c4003e266822240e020cce088a02e200e2001f1334111207010601047504450071000f899a0889038083008222803880208007c4cd044481c041514111409cc01c4003e26680ee20e020aaa088a044600e2001f1334077107010545044502230071000f899a03a283808222811180b880388007c4cd01d141c041114088c050401c4003e26680e020cce088a044602e200e2001f1334070105750545044502230071000f,0x899a088903b383808222813980388007c4cd044481d841c04199c111401c4003e266822240e8a0e46088a04e600e2001f1334111207450701067704750071000f899a088903a28380833b813980388007c4cd044481d141c04199c11d401c4003e266822240e8a0e020cce04e600e2001f1334111207450701066700800071000f899a088903a283808333803880308007c4cd044481d141c04199c01c40104003e266822240e8a0e0208ea04e600e2001f1334111207450701047502300071000f899a088903a283808228013980388007c4cd044481d141c04111409cc0200003e266822240e8a0e02088a04e600e2001f1334111207450701044502710071000f,0x899a088903b983808333822280388007c4cd044481dc41d141c04199c01c4003e266822240ee20e8a0cce088a00e2001f1334111207710745044502730071000f899a088903b883a28222811800388007c4cd044481dc41c40199c111401c4003e266822240ee20e020cee088a00e2001f1334111207710701066704450080000f899a088903b883808333822280308007c4cd044481dc41c041994111401c4003e266822240ee20e020c8a088a00e2001f1334111207710701044502270071000f899a088903b88380822281118040000244cd044481dc41c041114088c01c4001e266822240ee20cce0c02088a00e2001f1334111207670701066700710041000f,0x899a08b9038283808222811180388007c4cd045c81c04199c1804111401c4003e266822e40e020cce088a060200e2001f1334117207010545044502230071000f899a08a903a283808222811180388007c4cd044801dc41d141114088c01c4003e266822400ee20e020cce088a00e2001f1334112007710701047504450223000f899a089003a28380823a811180388007c4cd044801d141c04111409cc01c4003e266822400e8a0e02088a0446010000e11334111607710701044502230071000f899a088903bb83808222813980388007c4cd044481dd41c04111409cc01c4003e266822240ee60e8a088a04e600e2001f1334111207730701067704450071000f,0x899a08b903b883808222822081118007c4cd045c81dc41c041114088c00400012266822e40ece0e020cce088a00e2001f1334117207670701044502230071000f899a08b903a283918222811180388007c4cd045c81d141c04199c111401c4003e266822e40e8a0e020cce044600e2001f1334117207450701047502230071000f899a08b903a283808228011180388007c4cd045c81d141c04111409cc088c003e266822e40e8a0e02088a04e600e2001f1334117207450701044502300071000f899a08b903a283808222811180388007c4cd045c81d141c041114080401c4003e266822e40e460e020cce088a00e2001f1334117207100701066704450071000f,0x8aab03b8838082228199811180388007c4dd04cd044481d141c04199c01c4003e26e826680e020a8a088a044600e2001f1374111207230701067704450071000f89ba0889039183808333822280388007c4ce044581dc41c041114088c01c4003e267022240ee20e02088a044e00e2001f1334117211120745070106670071000f899a08b903ba83b88380822281118007c4cd045c81dd41c041114088c01c4003e266822e40ee20e8a0e02088a0446001f1334117207710745044502230071000f899a08b903b883808333822281118007c4cd045c81dc41c04199c111401c4003e266822e40ee20e0208ea088a0446001f1334117207710701045004450223000f,0x8aab088903a883918222811180388007c555844481d041c8c1114088c01c4003e2aac22240e460e020cce04e600e2001f1556111207230701066700800071000f8aab0889039183808333803880308007c555844481c8c1c04199c01c40144003e2aac22240e460e020cce00e20082001f1556111207230701045002730071000f8aab0889039183808222813980400007c555844481c8c1c04111409cc01c4003e2aac22240e460e02088a04e200e2001f1556111207230701044502630071000f8aab0889039183808220811180388007c555844481c04199c088c05c401c4003e2aac22240e020c02044600e20082001f1556111207010445032302730071000f,0x8aab099a038803808222811180400038455584cd01c0415c41114088c01c4003e2aac26680e020aa2088a044600e2001f1556133407010501044502730071000f8aab099a0380822281b8811180388007c55584cd01c0411140c0409cc01c4003e2aac26680e02088a044602e200e2001f1556117211120723070106670071000f8aab089003b8838082228118011180384555844801c8c1c04111409cc01c4003e2aac22400e460e02088a0446010000e1155611200710070104450273022300708aab088903b983918380833380388007c555844481dc41c8c1c04199c01c4003e2aac22240ee20e200cce044600e2001f1556111207710701066702230061000f,0x8aab099a03b88380823a822281118007c55584cd01dc41c041140088c01c4003e2aac26680ee20e02088a04e600e2001f1556133407710701044502300071000f8aab099a03b883808222811180400007c55584cd01dc41c041114088c00c4003e2aac26680ee20e02088a044200e2001f1556133407710701044502010071000f8aab099a03b883808220811180388007c55584cd01dc411140c04088c01c4003e2aac26680ea20e02088a044600e2001f1556133407450701047502230071000f8aab099a03a283808222813980388007c55584cd01d041c041114088c01c4003e2aac26680e460e02088a04e600e2001f1556133407100701044502730071000f,0x8b89088903808222813981118040000245c484448199c1114088c05c401c4003e2e240e020cce088a044602e200e2001f1576133411720771070104450223000f8abb099a03ba83808222811180388007c55d84cd01dc41c0411d41114088c003e2aec26680ee20e02088a044600e2001f1576133407450701047502230071000f8abb0889039183808222813980388007c55584cd045c81dc41c041114088c003e2aac266822240ee20e020cce00e2001f1556133407730701044502730071000f8aab099a03b983808222811180388007c55584cd01dc41d141114088c01c4003e2aac26680ee20e20088a044600e2001f1556133407710701066704450071000f,0x8b89088903a282228139811800388007c5c4844481d141114098c088c01c4003e2e2422240e8a088a0482044600e2001f1712111207410667044502230071000f8b890889039183338222813980388007c5c4844481c8c199c1114020001c4003e2e2422240e460cce088a00e200c2001f1712111207230667044500710041000f8b8908890391823a8228011180388007c5c4844481c8c11141104088c01c4003e2e2422240e46088a0446010000e200091712111207230445022300750071000f8b890889038282228139811180388007c5c4844481c04199c11d4088c0104003e2e2422240e020cce0882044600e2001f1712111207010445027302270071000f,0x8b89088903b983918333822280388007c5c4844481dcc199c1114088c01c4003e2e2422240ee20e460cce088a00e2001f1712111207710667045002230071000f8b89088903b883338222811800388007c5c4844481dc4199c1114088c01c4003e2e2422240ee20cce088a044600c2001f1712111207710667044102230071000f8b89088903b883328222811180388007c5c4844481dc419141114088c01c4003e2e2422240ece0e46088a04e600e2001f1712111207670667022300710041000f8b89088903b382228139811180388007c5c4844481d84199c1114088c01c4003e2e2422240e8a0e46088a04e600e2001f1712111207450667022300710041000f,0x8b8908b9038083338228011180388007c5c4845c81c04199c111409cc088c003e2e2422e40e020cce088a046000e2001f1712117207010667044502230071000f8b8908b9038083228222811180388007c5c4845c81c0411d4111409cc088c003e2e2422e40e0208a0088a04e60446001f171211720701045004450230022300708b8908b903808222813981118008000245c4845c81c041114089c088c01c4003e2e2422a40e020cce088a044600e2001f171211200701066704450223008000708b8908900380823a8222813981118007c5c4844801c0411d4111408c0088c01c22e2422400e0208a0088a04e6044600e11712111607010445027302230071000f,0x8b9a088903a283808222813980388007c5c4855d845c81c04111409cc088c003e2e242aac26680ee2088a044600e2001f1712155611720701066702230071000f8b890aab08b903808222813981118007c5c484cd045c81d141114088c01c4003e2e24266822e40e020cce088a00e2001f1712133411120771066704450071000f8b8908b9088903918333822280388007c5c4845c81dc41c04199c1114088c003e2e2422e40e8a0e46088a044600e2001f1712117207450701066702230071000f8b8908b903a283808222813981118007c5c4845c81c8c1c04199c111401c4003e2e2422e40e020cee088a04e60446001f1712117207010677044502230071000f,0x8bab088903b883918222811180388007c5d5844481c8c1c04111409cc01c4003e2ea422240e820cce088a044600e2001f1734171211720745044502230071000f8b9a0b8908b903808333822280388007c5cd05c4844481dc4199c111401c4003e2e6822e40ece0e02088a044600e2001f1734117207450723044502230071000f8b9a08b903a283808222811180388007c5cd045c81c8c1c04199c111401c4003e2e6822240ee60e8a088a044600e2001f1734111207730701066704450071000f8b9a088903b883a28222811180388007c5cd044481dc41c04199c111401c4003e2e6822240ece0e02088a04e600e2001f1734111207450723044502730071000f,0x8bbc0889039183808222813980388007c5de044481c041804088c01c40104003e2ee822240e8a0e46088a044600e2001f1774111207230701066704450071000f8bb90bab088903918222811180388007c5dc85c4844481c8c199c111401c4003e2ee422240ee20c8a088a044600e2001f1772111207450723044502230071000f8bb90889039183808333822280388007c5dc844481c0419141114088c01c4003e2eac2e6822e40e02088a044600e2001f1756173411120771044502230071000f8bab0b8908b903918222811180388007c5d585c4845c81c04199c088c01c4003e2eac2e2422e40e02088a04e60446001f1756111207730723044502230071000f,0x45de04cd045c81dc41c041114088c003e2ef026680e02088a044602e200e2001f1778111207230701066700710041000f]

def layer7 : Array Nat := #[0x888903808222813980118007800000000000444481c04111409cc0084003c00000000000222240e02088a046000e2000c00000000000111120701044502280071000f000000000000888903808222811380388007800000000000444481c041114088c01c4001c00000000000000022e24088a044602e2001e000000000000000117120445022301100070000000000000000088b903888222811180078000000000000000445c81c04111408cc003c000000000000000222e40e02088a0446003e00000000000000011132070104450273000f0000000000000000889003810222811180380000000000000000444801c041114089001c0000000000000000222240e8a0c4600e2001e00000000000000011112072306450071000f,0x888903a28311822280388007800000000000444481d14188c100401c4003c00000000000222240e8a08e2044600e2001e00000000000111120745044102230071000f000000000000888903a28200811180388007800000000000444481d0411d4088c01c4003c00000000000222240e8208ea04460082001e00000000000111120741044502230071000f000000000000888903918380832280388007800000000000444481c8c1914111401c4003c00000000000222240e460c02088a00e2001e00000000000111120701062704450071000f000000000000888903808311822280388007800000000000444481c0411d4088c0104003c00000000000222240e0208a0044e00e2001e00000000000111120701044502730030000f,0x889903808222813980388007800000000000444c81c04111409cc0084003c00000000000222640e02088a044600e2005e00000000000111320701044502230071000f000000000000889003808223022281118038000000000000444801c041114088c01c801c000000000000222400e02088a044600e2000a00000000000111180701044502230071000f000000000000888b03808228011180388007800000000000444581c041114089c01c4003c000000000002222c0e02088a0446010000e000000000000111160701044502230071000f000000000000888903b88322811180388007800000000000444481d441114088c01c4003c00000000000222240e8a0e460cce00e2001e00000000000111120745070106230071000f,0x8b890222811180b880388007800000000000455584cd01c04199c01c4003c000000000002266822e40e02088a04e6001e000000000001133411200701044502300070000000000000899a0889038083228038800780000000000044cd01c041114088c05c4003c00000000000222e40e220e02088a0446001e00000000000111720711044502230071000f00000000000088b903808222811981118007800000000000445c81c04111408cc01c4003c00000000000222e40e02088a044600e2003e00000000000111720701044502230031000f000000000000889a03808222811180388007800000000000444c81dc41c041114088c003c00000000000222640e020cce088a00e2001e00000000000111320701044502730223000f,0x888903808222811180388020000780000000444481c041114088c01c400d0003c0000000222240e02088a044600e20060001e00000001111207010445022300710030000400000000888903808222811180388018000100000000444481c041114088c01c40094003c0000000222240e02088a044600e20046001e00000001111207010445022300710022000f00000000888903808222811180388010800780000000444481c041114088c01440084003c0000000222240e02088a040200e20046001e00000001111207010441022300710010000400000000888903808202811180388020800780000000000045c4845c81dc41114088c003c0000000000022e240e02088a044602e2001e000000000001171207010445022301100070,0x888903808222811180400038800300000000444481c041114088c020001c400140000000222240e02088a0446010000e2000800000001111207010445022300800041000f00000000888903808222811180400020800200000000444481c041114088c01dc01c4003c0000000222240e02088a044600ec00e2001e00000001111207010445022300750071000f000000008889038082228111803a8020800780000000444481c041114088c01cc0104003c0000000222240e02088a044600e60046001e00000001111207010445022300720041000f00000000888903808222811180388033800780000000444481c041114088c01c4010c003c0000000222240e02088a044600e20084001e00000001111207010445022300710041000f,0x888903808222811800388011800780000000444481c041114089c020001c4003c0000000222240e02088a044e010000e2000800000001111207010445022700750071000f00000000888903808222811380388020800780000000444481c041114089c01c40084003c0000000222240e02088a044800e20082001e00000001111207010445022400710021000f00000000888903808222811180c00038800780000000444481c041114088c05c801c4003c0000000222240e02088a044602e200e2001e00000001111207010445022301710041000f00000000888903808222811180b88008000200000000444481c041114088c050401c4003c0000000222240e02088a0446022000e2000800000001111207010445022301050071000f,0x888903808222813980400011800780000000444481c04111409cc01c400c0003c0000000222240e02088a04e600e20046001e00000001111207010445027300710021000f00000000888903808222813980208010800780000000444481c04111409cc0084004000100000000222240e02088a04ce044600e2001e00000001111207010445026302300071000f00000000888903808222813181118038800780000000444481c041114098c01c40084003c0000000222240e02088a0482044600e2001e00000001111207010445023300710041000f00000000888903808222811980388010800780000000444481c04111408c0089c01c4003c0000000222240e02088a0460044600e2000c000000011112070104450230020100710002,0x888903808222819181398038800780000000444481c0411140c8c08c001c4003c0000000222240e02088a050000e20046001e00000001111207010445027702270071000f00000000888903808222813b81118038800780000000444481c04111409d0089001c4003c0000000222240e02088a04e8044600e2001e00000001111207010445027302330071000f00000000888903808222813981180038800100000000444481c04111409cc089c01c4003c0000000222240e02088a04e6044800e2001e00000001111207010445027302230080000400000000888903808222813981118038800780000000444481c04111409cc088c0184003c0000000222240e02088a04e604460060001e00000001111207010445027302230023000f,0x888903808238822281118038800780000000444481c0411c41114088c0104003c0000000222240e0208ce088a044600e2001e00000001111207010465044502730021000f00000000888903808232822281118038800780000000444481c041194088c01c40104003c0000000222240e0208aa044600e20082001e00000001111207010450022302010071000400000000888903808228011180400038800200000000444481c041140088c01d401c4003c0000000222240e02088e044600e20082001e00000001111207010446022300710041000f00000000888903808222822081118038800780000000444481c0411141084088c01c4003c0000000222240e02088a080204e60042001e00000001111207010445033002230071000f,0x88890380823a822281138038800780000000444481c0411d41114089001c4003c0000000222240e0208ea088a044600e2001e00000001111207010475044502230061000f0000000088890380823a822281118028800780000000444481c0411d41114088c0104003c0000000222240e0208ea0882044600e2001e00000001111207010475040102230041000f0000000088890380823a813981118020800780000000444481c0411d4098c088c0104003c0000000222240e0208ea046004460082001e00000001111207010475022300800041000f0000000088890380823a811180388028000780000000444481c0411d4088c01c40114003c0000000222240e0208ea044600e20082001e00000001111207010475022300410021000f,0x8889038082a8822281118038800780000000444481c0415401114088c01c4003c0000000222240e020a8c088a044600e2001e00000001111207010545044502230071000f00000000888903808283022281118038800780000000444481c04120011d4088c0104003c0000000222240e02090008a0044600e2000800000001111207010480044502230071000400000000888903808240022281118020800780000000444481c0411dc1114088c01c4003c0000000222240e0208ec088a044600e2001e00000001111207010475045002230041000f0000000088890380823a822281398118000780000000444481c0411d4111409cc0084003c0000000222240e0208ea088a046600e2001e000000011112070104750445023000710002,0x888903808322811181080038800780000000444481c041914088c020001c4003c0000000222240e020c8a044600e20082001e00000001111207010645022300710010000400000000888903808322811180388008000100000000444481c0418c0188c111401c4003c0000000222240e020c460c02088a00e2001e00000001111207010623047104450071000f00000000888903808311822281398038800780000000444481c04188c111408c001c4003c0000000222240e020c46088a010000e2001e00000001111207010623044500710041000f00000000888903808311822280388010800780000000444481c0415d41114088c01c4003c0000000222240e020ae2088a044600e2001e00000001111207010555044502230071000f,0x888903808333822280388011800780000000444481c04199c111401c40084003c0000000222240e020cce0882044600e2001e00000001111207010667023000710041000f00000000888903808333811180400020800780000000444481c04199c088c01c40144003c0000000222240e020cce044600e2008a001e00000001111207010667022300710041000f00000000888903808333803880208010800780000000444481c0419941114088c01c4003c0000000222240e020cc6088a044600e2001e00000001111207010661044502230071000f00000000888903808328022281118038800780000000444481c04191c1114088c01c4003c0000000222240e020c8a088a044600e2001e00000001111207010645023002230071000f,0x888903808334022281120038800780000000444481c0419a01114088c01c4003c0000000222240e020cce0c46088a00e2001e00000001111207010667047502230041000f00000000888903808333822801180038800780000000444481c04199c1140088c01c400180000000222240e020cce08a000e20042001e00000001111207010667044503230071000f00000000888903808333822281398010800780000000444481c04199c111408cc01c4003c0000000222240e020cce088a046000e2000c00000001111207010667044502270071000f00000000888903808333822281120038800780000000444481c04199c1114088c01c4003c0000000222240e020cce088a044600e2000e00000001111207010667044500710030000f,0x88890381023a822281118038800780000000444481c08111409cc088c01c4003c0000000222240e04088a044600e20082001e00000001111207020445022300710021000f0000000088890380833b823a81118020800780000000444481c0419dc111409cc0084003c0000000222240e020cee088a046600e2001e00000001111207010677044502300071000f0000000088890380833b822281118038800780000000444481c0419dc1114088c0184003c0000000222240e020cee088a00e20042001e00000001111207010677022300710041000f0000000088890380833a822281118038800780000000444481c0419cc188c111401c4003c0000000222240e020ce6088a044600e2001e000000011112070106700445022300710006,0x888903918222810080388020800780000000444481c8c1114080401c4004000100000000222240e420e20088a044600e2001e00000001111207210701066704450071000f00000000888903908380822281398038800780000000444481c44199c1114088c01c4003c0000000222240e2208ea088a044600e2001e00000001111207110445022300710041000f00000000888903888222811180388010800780000000444481c401c04189c111401c4003c0000000222240e200e0208ea04460082001e00000001111207100701044502730021000f00000000888903880380822281138038800780000000444481c401c041114088c01c400180000000222240e0a0e02088a044e00e2001e00000001111207020667044502230071000f,0x888903918380833380388020800780000000444481c8c1c041914111401c4003c0000000222240e460e020c46088a00e2001e00000001111207230701060104450071000f00000000888903918380823a82228139800780000000444481c8c1c0411d4088c0104003c0000000222240e460e02088a050000e2001e00000001111207230701044502730080000f00000000888903918380822281388038800780000000444481c8c1c041114098c01c4003c0000000222240e460e02088a046600e2001e00000001111207230701044502270071000f00000000888903918380822281120038800780000000444481c8c1c041114084001c4003c0000000222240e460cce0c02088a00e2001e00000001111207230645044502230071000f,0x888903a08222811180388008000100000000444481d041114088c01c4004000040000000222240e660e22088a044600e2001e00000001111207330701044502330071000f00000000888903980380833382228038800780000000444481cc01c04111409cc01c4003c0000000222240e600e02088a044600e2001e00000001111207270701044502270071000f00000000888903920381022281118038800780000000444481c901c041114089001c4003c0000000222240e460e22088a044600e2001e00000001111207230705044502230071000f00000000888903918381022281118038800780000000444481c8c1c0419dc111401c4003c0000000222240e460e020ce0088a00e2001e00000001111207230701066704500071000f,0x888903a08333811180388020800780000000444481d0411d41114088c01c4003c0000000222240e8208ea088a04460082001e00000001111207410475022300710041000f00000000888903a08228022281118038800780000000444481d0411141104088c01c4003c0000000222240e82088a0802044600e2001e00000001111207410445027302230071000f00000000888903a08222813181118038800780000000444481d04111408c0088c01c4003c0000000222240e82088a0446010000e2001e00000001111207410445022300800041000f00000000888903a08222811180388028000780000000444481d041114088c01c40104003c0000000222240e82088a044600e20042001e000000011112074104450223007100100004,0x888903a28380822281118038800780000000444481d141c041104088c01c4003c0000000222240e8a0e02080a044600e2001e00000001111207450623044502230071000f00000000888903a2823a820081118038800780000000444481d1411c41114088c01c4003c0000000222240e8a08e20802044600e2001e00000001111207450445044102230071000f00000000888903a28200813981118038800780000000444481d141004088c020001c4003c0000000222240e8a0802044600e20082001e00000001111207450401022300710021000f00000000888903a08391822281118038800780000000444481d041c401114088c01c4003c0000000222240e820e0208ea04460082001e00000001111207410667044502230071000f,0x888903a28391822801118038800780000000444481d141c8c111409cc01c4003c0000000222240e8a0e46088a046000e2001e00000001111207450721044502230071000f00000000888903a28388822281118038800780000000444481d141c0c1114088c01c4003c0000000222240e8a0e04088a044600e2001e00000001111207450701066702300071000f00000000888903a28380833380388010800780000000444481d141c04188c111401c4003c0000000222240e8a0e0208ea04460082001e00000001111207450701045002230071000400000000888903a28380822281398010800780000000444481d141c04111408cc01c4003c0000000222240e8a0e02088a044e00e2001e00000001111207450701044502240071000f,0x888903b383a2820081118038800780000000444481d9c1c04111408c001c4003c0000000222240ece0e02088a044600e2001e00000001111207650701044502230071000f00000000888903b183a0822281118038800780000000444481d541c441114088c01c4003c0000000222240ea00e82088a044600e2001e00000001111207500701044502230071000f00000000888903a80380820281118038800780000000444481d1c1c041114088c01c4003c0000000222240e8c0e04088a044600e2001e00000001111207460701044502230071000f00000000888903a283a0822281118038800780000000444481d141c8c1c04199c01c4003c0000000222240e8a0e460cce088a00e2001e00000001111207450723047502230071000f,0x888903b88381822281118038800780000000444481dc41c081114088c01c4003c0000000222240ee20e020cce088a0042001e00000001111207710701062304450071000f00000000888903b88380823a81118020800780000000444481dc41c041140088c01c400100000000222240ee20e02088a046600e2001e00000001111207710701044502300071000200000000888903b88380822281138038800780000000444481dc41c041114089001c4003c0000000222240ee20e02088a04460100000800000001111207710701044502230061000f00000000888903b88380822281118018000780000000444481dc41c041114088c008c003c0000000222240ee20c8a088a044600e2001e00000001111207710445022302100071000f,0x888a03808222811180388020800780000000444501c041114088c01c40084003c0000000222240eee0e02088a044600e2001e00000001111207750701047502230041000f00000000888903ba8380822081118038800780000000444481dcc1d141114088c01c4003c0000000222240ee60e02088a046000e2001e00000001111207720702044502230071000f00000000888903b883a8022281118038800780000000444481dc41d14199c088c01c4003c0000000222240ee20e8a08ea044600e2001e00000001111207710745045002230071000f00000000888903b883a2822081118038800780000000444481dc41d041114088c01c4003c0000000222240ee20e22088a044600e2001e00000001111207710705044502230071000f,0x888b03808222813981118038800780000000444581c04111408c0088c01c4003c00000002222c0e02088a044e044600e2001e00000001111607010445022302010071000f00000000888b03808222811180400038800780000000444581c041114088c020001c4001000000002222c0e02088a044600ea00e2001e00000001111607010445022300710041000f00000000888b03808222811180388010800780000000444501dc41c041114088c01c4003c0000000222280e8a0e02088a044600e2001e00000001111407230701044502230071000f00000000888a03808333822281118038800780000000444501c0411d41114088c01c4003c0000000222280e02088a04e6044600e2001e00000001111407010445022302010071000f,0x8899038082228111803880080000800000004448044481d041114088c01c4003c0000000222400e8a0e02088a044600e200020000000111200701066704450223007100010000000088900380823a822281118038800080000000444801c04111409cc088c01c400040000000222400e02088a044600e20082000200000001112007010445022300710021000100000000888c03808333822281118038800780000000444581dc41c041114088c01c4003c00000002222c0e8a0e02088a044600e2001e00000001111607230701044502230071000f00000000888b03880380822281118038800780000000444581c141c041114088c01c4003c00000002222c0e020cce088a044600e2001e00000001111607010475044502230071000f,0x889903808232822281118038800780000000444c81c0411401114088c01c4003c0000000222640e02088a0802044600e2001e00000001113207010445027302230071000f00000000889903808222813981118010800780000000444c81c04111409cc01c40084003c0000000222640e02088a0460044600e2001e00000001113207010445022302010071000f00000000889903808222811180400038800780000000444c81c041114088c01c40104003c0000000222640e02088a044600e20062001e00000001113207010445022300710030002000000000889903808222811180388018000780000000444c81c041114088c01c40084003c0000000222640e02088a044600e200200008000000011132070104450223007100100002,0x88b903808222811981118038800780000000445c81c041114088c01c400c4003c00000002228022640e02088a044600e2001e00000001114011120701044502230071000f00000000889a03808222811180400038800780000000444d01c041114088c01c4008c003c00000002226422400e02088a044600e2001e00000001113207710701044502230071000f00000000889903b88380822281118010800780000000444c81d141c041114088c01c4003c0000000222640e460e02088a044600e2001e00000001113207210701044502230071000f00000000889903880380822281118038800780000000444c81c04199c1114088c01c4003c0000000222640e020cce088a00e20042001e00000001113207010475044502230071000f,0x899a0380828082228111803880078000000044cd01c041114088c05c401c4003c0000000226680e02088a0446022000e2001e00000001117611160701044502230071000f0000000088b908990380822281118038800780000000445c844801dc41c041114088c003c0000000222e422400e0208ea088a0446001e00000001117211200701044502730223000f0000000088b908900380822281180111803800000000445c844581c041114088c01c4003c0000000222e422240e020c46088a00e2001e00000001117211120701047502230041000f0000000088b908890380822281398118000780000000445c844481c041114089c01c4003c0000000222e422240e02088a04460100000800000001117207110701044502230071000f,0x899a0890038082228111804000380000000044cd044801c041114080401c4003c000000022668222c0e02088a044600e2001e00000001133411120745070106670071000f00000000899a08890380833b8222803880078000000044cd044481c04199c01c40104003c00000002266822240e020c8a088a00e2001e00000001133411120701062304450071000f00000000899a0889038083008222803880078000000044cd044481c0411d4088c0104003c00000002266822240e02088a04e60100001e00000001133411120701044502710071000f00000000899a0889038082228131803880078000000044cd044481c041114089c01c4003c00000002266822240e02088a044600e2000e00000001133407010545044502230071000f,0x89a008b9038082228111803880078000000044d0044481c04111409cc01c4003c000000022670222c0e02088a044600e2001e00000001133811120701044502270071000f00000000899a08c0038082228111803880078000000044cd045c81dc41c041114088c003c00000002266822e40e020cce088a00e2001e00000001133411720701047504450223000f00000000899a08b9038082228139811180078000000044cd045c81c04111409cc01c4003c00000002266822e40e02088a046000e2001e00000001133411720701044502010071000f00000000899a08a9038082228111803880078000000044cd044c81c041114088c01c4003c00000002266822400e020cce088a00e2001e00000001133411200701044502730071000f,0x8aab099a0380833382228038800780000000455584cd01c041140088c01c4003c000000022aac26680e02088a04e600e2001e00000001155613340701044502300071000f000000008aab099a0380822281008038800780000000455584c481c041114088c01c4003c000000022aac22640e02088a044600e2001e000000011556112007100701044502230070000000008aab089003808333811180388007800000004555844801c04111408c0088c01c0000000022aac22400e02088a0446010000e000000001155611120751044502230071000f000000008aab088903a08222811180388007800000004555844481c8c1c04199c01c4003c000000022aac22240e020cce00e20042001e00000001155611120701044102230071000f,0x8b89088903a802228111803880078000000045c4844481d041114088c01c4003c000000022e2422240e60088a044600e2001e00000001171211120723066704450071000f000000008b890889039182228139803880078000000045c4844481c841114088c01c4003c000000022e2422240e0a088a044600e2001e00000001171211120701044502270071000f000000008b89088902a282228111803880078000000045c4844481114088c05c401c4003c000000022e240e02088a044602e200e2001e00000001157613340701044502230071000f000000008abb08990380822281118038800780000000455d844801c041114088c01c4003c000000022aec22240e02088a044600a2001e00000001155613341112070106670071000f,0x8b8908b903a282228111803880078000000045c4845c81c8c1114088c01c4003c000000022e2422e40e0208ea088a0446001e00000001171211720701044502730223000f000000008b8908a9038082228111803880078000000045c4844c81c041114088c01c4003c000000022e2422400ee2088a044600e2001e00000001171211200745044502230071000f000000008b890890039182228111803880078000000045c4844801c0411401114088c01c0000000022e2422400e02088a0460044600e0000000011712112007010445022300800070000000008b89088b038082228111803880078000000045c4844481dd41114088c01c4003c000000022e2422240ee6088a044600e2001e00000001171211120767044502230071000f,0x888903808222811180388022801180078000444481c041114088c01c4008c00400010000222240e02088a044600e200420020000c00000001177211120745044502230071000f000000008bab0890038082228111803880078000000045d5844481dc41114088c01c4003c000000022eac22240e46088a044600e2001e00000001175211120741044502230071000f000000008b9a08b9038082228111803880078000000045cd044481d141114088c01c4003c000000022e6822240e020cce088a00e2001e00000001173411120701062304450071000f000000008b9a0889038082228139803880078000000045cc844c81c041114088c01c4003c000000022e2c222c0e02088a044600e2001e00000001171211720771070104450223000f,0x888903808222811381118040003880078000444481c041114089c088c020001c40010000222240e02088a044e044600ea00e2001e00011112070104450227022300710041000f0000888903808222811381008038800800020000444481c041114088c081401c400400010000222240e02088a04460402010000e200080001111207010445022302010071001000060000888903808222811181008038800800028000444481c041114088c080401c400400010000222240e02088a044602e200e20082001e00011112070104450223017100710021000f0000888903808222811180b88038800800020000444481c041114088c050401c40104003c000222240e02088a0446022000e20082001e000111120701044502230080007100230004,0x888903808222813981118040002280078000444481c04111409cc088c020000400010000222240e02088a04e6044600ea00e2001e0001111207010445027302230075001000040000888903808222813981118038802280078000444481c04111409cc088c01c400400018000222240e02088a04e6044600e20020000a0001111207010445027302230071001000040000888903808222813981118010800800020000444481c04111409c4088c01c400400010000222240e02088a04ce0446010000e2001e00011112070104450263022300710010000400008889038082228118011180b8803880078000444481c04111408c0088c020001c40010000222240e02088a0460044600ea00e2001e00011112070104450230022300710025000f,0x888903808222822081180111803880078000444481c041114101409cc088c01c4003c000222240e02088a080204e6046000e2001e00011112070104450401027302230071000f0000888903808222820081318111803880078000444481c0411140c8c088c01c40104003c000222240e02088a0646044600e20020000800011112070104450301022300710041000f0000888903808222814001118040003880020000444481c04111409dc09cc088c01c4003c000222240e02088a04ee044600ea00e2001e0001111207010445027302300071001000040000888903808222813981138038800800020000444481c04111409cc088c05c401c4003c000222240e02088a04e60446022000e2001e000111120701044502730223008000710004,0x888903808238822281180111803880078000444481c04119c1114088c01c4008c003c000222240e0208ca088a04e6044600e2001e00011112070104650445023002230071000f000088890380822a822281398111803880078000444481c041140111409cc08c001c4003c000222240e0208a0088a04e6044600e2000800011112070104500445026302230071000f0000888903808228022281118100803880020000444481c0411401114088c05c401c4003c000222240e0208a0088a044600e20046001e0001111207010450022302010071001000040000888903808223822281398111803880078000444481c04111c1114088c01c40084003c000222240e02088c088a04e6044600e2001e00011112070104450441027302230071000f,0x88890380823a822801180111803880078000444481c0411d411140a00088c01c4003c000222240e0208ea088a04e6046000e2001e00011112070104750445027302230071000f000088890380823a822281398111802080078000444481c0411d4111409cc088c00400010000222240e0208ea088a04e604460020000400011112070104750445026302230071000f000088890380823a822281318111802080078000444481c0411d4111408c0088c01c40008000222240e0208ea088a046004460082001e00011112070104750445022302100071000f000088890380823a8222811180b8803880078000444481c0411d41114088c044001c4003c000222240e0208ea088a044600e20046001e00011112070104710445027302230071000f,0x888903808300822281118040003880078000444481c0418041114088c01c40184003c000222240e020c02088a044600e20082001e0001111207010601044502230071001000060000888903808300822281118038800800020000444481c0415d415141114088c01c4003c000222240e020aea08ea088a044600e2001e00011112070105750445022301710071000f00008889038082a2823a82228111803880078000444481c041514111409cc088c01c4003c000222240e020a8a088a0460044600e2001e00011112070105450445022301710071000f00008889038082a2822281118040003880078000444481c0415141114088c01c40104003c000222240e020a8a088a044600e20042001e00011112070105010445022300710041000f,0x888903808322822802228111803880078000444481c04191411141004088c01c4003c000222240e020c8a088a04e6044600e2001e00011112070106450445023002230071000f0000888903808322822281118108003880078000444481c0419141114088c020001c4003c000222240e020c8a088a044600e20082001e00011112070106450445022300710021000f0000888903808322822281118038800800020000444481c0419141114088c01c400400008000222240e020c8a088a044600e2002000020001111207010645022302010071001000040000888903808311823882228111803880078000444481c04188c1114100409cc01c4003c000222240e020c46088a0446010000e2001e00011112070106230445022300710041000f,0x888903808333822281118038803080078000444481c04199c1114088c01c40144003c000222240e020cce088a044600e20082001e00011112070106670445022300710030000f0000888903808333822281118038801180078000444481c04199c1114088c01c40084003c000222240e020cce088a010000e20046001e0001111207010667044500710021001000060000888903808333822280388010800800010000444481c04199c1004088c01c40104003c000222240e020cce0446010000e2008a001e0001111207010667022300710041001000060000888903808333811180388020800800020000444481c04198c11141104088c01c4003c000222240e020ca00c8a088a044600e2001e00011112070106450475044502230071000f,0x888903808333822281180040003880078000444481c04199c111408c001c40184003c000222240e020cce088a046000e20082001e00011112070106670445023000710021000f00008889038083338222811180b8803880078000444481c04199c1114088c044001c4003c000222240e020cce088a0446010000e2000c0001111207010667044502230080007100040000888903808333822281118040003080078000444481c04199c1114088c02000104003c000222240e020cce088a044600ee00e2001e00011112070106670445022300750071000f0000888903808333822281118039803880078000444481c04199c1114088c01c801c4003c000222240e020cce088a044600e200e0001e00011112070106670445022300710067000f,0x88890380833382a282228111803880078000444481c04199c12001114088c01c4003c000222240e020cce08ea088a046000e2001e00011112070106670475044502230061000f0000888903808333823a82228111802080078000444481c04199c11d4088c01c40104003c000222240e020cce08e2088a044600e2001e00011112070106670465044502230071000f0000888903808333822801118040003880078000444481c04199c1140088c01c40184003c000222240e020cce08a0044600e20082001e00011112070106670445044102230071000f0000888903808333822281398118003880078000444481c04199c111409cc088c0184003c000222240e020cce088a04e600e20042001e00011112070106670445026302230071000f,0x88890380833a832282228111803880078000444481c0419d411d41114088c01c4003c000222240e020ce60c46088a080200e2001e00011112070106730471044502230071000f0000888903808339822282008111803880078000444481c0419cc111409cc088c01c4003c000222240e020ce00cce088a00e20042001e00011112070106700667022300710041000f0000888903808338023a82228111803880078000444481c0419c01114088c01c40104003c000222240e020cce0cc2088a044600e2001e00011112070106670645044502230071000f0000888903808333831183008222803880078000444481c04199c1804111408c001c4003c000222240e020cce0c02088a00e20042001e00011112070106670601022300710041000f,0x888903810380822281118038802080078000444481c041a0011d41114088c01c4003c000222240e020cee0cce088a00e20042001e00011112070106770667022300710041000f000088890380833b824002228111803880078000444481c0419dc11d4111408c001c4003c000222240e020cee08ea088a044600e2001e00011112070106770475044502230041000f000088890380833b823a81118038802080078000444481c0419dc111409cc08c001c4003c000222240e020cee088a04e6044600e2001e00011112070106770445027300710021000f000088890380833b822281118040003880078000444481c0419dc1114088c01c40184003c000222240e020cee088a044600e20082001e00011112070106770445022300710021000f,0x888903880380822281398118003880078000444481c401c04111409cc088c01c4003c000222240e200e02088a04e600e20042001e00011112071007010445026302230071000f0000888903880380822281118040003880020000444481c401c041114088c02000104003c000222240e200e02088a044600ea00e2001e00011112071007010445022300710041000f0000888903880380820281118038802080078000444481c141c0411d41114088c01c4003c000222240e0a0e02088a0460044600e2001e00011112070507010445022300800071000f0000888903828380822281118040003880020000444481c141c041114088c01d401c4003c000222240e0a0e02088a044600e20082001e00011112070307010445022300710041000f,0x888903908380823282228111803880078000444481c841c04111409cc01c40084003c000222240e420e02088a0446010000e2001e00011112072107010445022300710041000f0000888903888380822281118038802080078000444481c401c0419dc1114088c01c4003c000222240e200e020cce088a046000e2001e0001111207100701066704450223007100060000888903880380833382228038801080078000444481c401c04199c088c01c40104003c000222240e200e020c8e088a044600e2001e00011112071007010645044502230071000f0000888903880380823a82228111803880078000444481c401c0411d41114088c0104003c000222240e200e0208ea044600e20082001e00011112071007010445044102230071000f,0x888903918380822281118040003880020000444481c8c1c041114088c02000104003c000222240e460e02088a044600ea00e2001e00011112072307010445022300730071000f0000888903918380822281118039003880078000444481c8c1c041114088c01c40184003c000222240e460e02088a044600e200a2001e00011112072307010445022300710045000f0000888903918380822281118038802080078000444481c8c1c041114088c01c400400018000222240e460e02088a044600e20020000a0001111207230701044502230071001000040000888903918380822281008038802080078000444481c8c1c041114080401c400400010000222240e46088a0446040200e20020000800011112072107010667044500710021000f,0x888903918380822281400040003880078000444481c8c1c04111409cc08c001c4003c000222240e460e02088a04e6010000e2001e00011112072307010445027300710041000f0000888903918380822281398038801080078000444481c8c1c04111409cc01c400400010000222240e460e02088a04e600e2002000040001111207230701044502730071001000010000888903918380822281318111803880078000444481c8c1c041114098c01c40104003c000222240e460e02088a0460010000e2001e00011112072307010445023000710041000f0000888903918380822281180038800800020000444481c8c1c041114089c01c400400010000222240e460e02088a044602e200e2001e00011112072307010445022300800071000f,0x888903918380823a82228139803880078000444481c8c1c0411d4111408c001c4003c000222240e460e0208ea088a04460082001e00011112072307010475022300710041000f0000888903918380823882228111803880078000444481c8c1c0411941114088c01c4003c000222240e460e0208aa088a044600e2001e00011112072307010450044502730071000f0000888903918380822802228118003880078000444481c8c1c041140088c01c400400010000222240e460e02088e088a044600e2001e00011112072307010446044502230071000f0000888903918380822282208111803880078000444481c8c1c0411141014088c01c4003c000222240e460e02088a080204e600e2001e00011112072307010445028002730071000f,0x888903918380833383118222803880078000444481c8c1c04199c1804111401c4003c000222240e460e020cce08ea088a00e2001e00011112072307010667045004450071000f0000888903918380833382228200803880078000444481c8c1c04199c111409cc01c4003c000222240e460e020cce088a046000e2001e00011112072307010667044500800071000f0000888903918380833382228038803080078000444481c8c1c04199c111401c40104003c000222240e460e020cce088a00e20042001e0001111207230701066704450071001000060000888903918380833382228038800800020000444481c8c1c04199c111401c400400008000222240e460e020cce088a00e20020000200011112072307010667022300710041000f,0x888903980380833382228111803880078000444481cc01c0411d41114088c01c4003c000222240e600e02088a04e6046000e2001e00011112073007010445027302230071000f0000888903980380822281118040003880078000444481cc01c041114088c01c40104003c000222240e4e0e02088a044e00e2002000080001111207270701044502230071001000040000888903918388038083338222803880078000444481c8c1c401c04111409cc01c4003c000222240e460e0a088a044600e20020000800011112072307010677066704450071000f0000888903918380833b823a8222803880078000444481c8c1c0419dc111409cc01c4003c000222240e460e020ce00cce088a00e2001e00011112072307010670045004450071000f,0x888903a08380823a81118038802080078000444481d041c0411401114088c01c4003c000222240e820e02088a0882044600e2001e00011112074107010445026302230071000f0000888903a08380822281180111803880078000444481d041c041114088c020001c4003c000222240e820e02088a044601000082001e00011112074107010445022300710050000f0000888903a08380822281118038802080078000444481d041c041114088c01c400400010000222240e820e02088a044600e20020000400011112074106670445022300710041000f0000888903980391838083338222803880078000444481cc01c8c1c04111409cc01c4003c000222240e600e200e02088a04e600e2001e00011112073007010667044502300071000f,0x888903a2838082228111803a803880078000444481d141c041114088c01cc01c4003c000222240e8a0e02088a044600e400e2001e00011112074507010445022300710061000f0000888903a28380822281118038802880078000444481d141c041114088c01c40104003c000222240e8a0e02088a044600e20060001e00011112074507010445022300710023000f0000888903a28380822281118038801080078000444481d141c041004088c01c40104003c000222240e8a088a080204e6044600e2001e00011112074107230445022300710041000f0000888903a08388022281118038802080078000444481d041c04199c088c01c40104003c000222240e820e0208ea088a044600e2001e00011112074107010475044502230041000f,0x888903a28380823882228111803880078000444481d141c04114008c0088c01c4003c000222240e8a0e0208a00446010000e2001e00011112074507010450022300710041000f0000888903a28380822282208111803880078000444481d141c0411140a00088c01c4003c000222240e8a0e02088a04e6046000e2001e00011112074507010445027300710021000f0000888903a28380822281318111803880078000444481d141c0411140904088c01c4003c000222240e8a0e02088a0446042000e2001e00011112074507010445022301710071000f0000888903a283808222811180a0803880078000444481d141c041114088c020001c4003c000222240e8a0e02088a0446010000e2000800011112074507010445022300800041000f,0x888903a28380833381180111803880078000444481d141c04199c088c020001c4003c000222240e8a0e020cce044600e200c2001e00011112074507010667022300710041000f0000888903a28380833381118038800800030000444481d141c04199c088c01c400400010000222240e8a0e020cce044600e20020000400011112074507010645044502230071000f0000888903a28380824002228111803880078000444481d141c0411d41114088c01c4003c000222240e8a0e0208ea088a04460082001e00011112074507010475023002230071000f0000888903a28380823a81118040003880078000444481d141c0411d4088c01c40104003c000222240e8a0e0208ea044600e200200008000111120745070104750223007100100002,0x888903a28391823a82228111803880078000444481d141c8c11401114088c01c4003c000222240e8a0e46088a0802044600e2001e00011112074507230445027302230071000f0000888903a28391822281180111803880078000444481d141c8c1114088c020001c4003c000222240e8a0e46088a044600e20082001e00011112074507230445022300710021000f0000888903a28391822281118038800800020000444481d141c8c1114088c01c400400008000222240e8a0e46088a044600e20020000200011112074507210445022300710021000f0000888903a28380833b82228111803880078000444481d141c0419c01114088c01c4003c000222240e8a0e020cce088a046000e2001e00011112074507010667044500710021000f,0x888903a803a2839182228111803880078000444481d401d041114088c01c40104003c000222240ea00e020ce0088a044600e2001e00011112075007010667044502230071000f0000888903a80380824002228111803880078000444481d401c0411d41114088c01c4003c000222240ea00e02088a04e6044600e2001e00011112075007010445022300800071000f0000888903a80380822281118038802080078000444481d141d041114088c01c40104003c000222240e8a0e600e46088a044600e2001e00011112074507230710044502230071000f0000888903a28391838083338222803880078000444481d141c8c1c04111409cc01c4003c000222240e8a0e460e02088a046000e2001e00011112074507230667044502230071000f,0x888903b38380833802228111803880078000444481d9c1c04199c111408c001c4003c000222240ece0e020cce088a044600e2001e00011112076707010667044500710021000f0000888903b38380833381118038802080078000444481d9c1c0411d41114088c01c4003c000222240ece0e02088a04e6044600e2001e00011112076707010445023002230071000f0000888903b38380822281118040003880078000444481d9c1c041114088c01c40184003c000222240ece0e02088a044600e20082001e00011112076707010445022300710021000f0000888903b28380822281118038801080078000444481d8c1d041114088c01c40104003c000222240ec60e02088a04c6044600e2001e00011112076307010445022300710041000f,0x888903b88380822281118038801800078000444481dc41c041114088c01c4008c003c000222240ee20e02088a044600e20020000c0001111207710701044502230071001000050000888903b88380822281118038800800020000444481dc41c041114088c01040084003c000222240ee20e02088a04460042002000080001111207710701044102230071001000040000888903b88222811181008038800800020000444481dc01c04199c1114088c01c4003c000222240ece0e8a0e46088a044600e2001e00011112076707300701044502230071000f0000888903b38391838083338222803880078000444481d9c1c8c1c04111409cc01c4003c000222240ece0e460e02088a046000e2001e00011112076707010677044502230071000f,0x888903b88380822281398038801080078000444481dc41c041114098c088c01c4003c000222240ee20e02088a0460044600e2001e0001111207710701044502300223007100020000888903b88380822281138038800800020000444481dc41c041114088c084001c4003c000222240ee20e02088a0446010000e2000800011112077107010445022300800045000f0000888903b88380822281118040002080078000444481dc41c041114088c0200008c003c000222240ee20e02088a044601000020000800011112077107010445022300750071000f0000888903b8838082228111803a800800020000444481dc41c041114088c01c40140003c000222240ee20e02088a044600e2008a001e00011112077107010445022300710041000f,0x888903b88380823a82228111802080078000444481dc41c0411d41114088c00400010000222240ee20e0208ea088a04460020000400011112077107010475044102230071000f0000888903b88380823a81118038802080078000444481dc41c0411941114088c01c4003c000222240ee20e0208aa088a044600e2001e00011112077107010450044502230071000f0000888903b88380822802228111803880020000444481dc41c041140088c01c400400010000222240ee20e02088e088a044600e2001e00011112077107010446044502230071000f0000888903b88380822282208111803880078000444481dc41c0411141014088c01c4003c000222240ee20e02088a0500044600e2001e00011112077107010445027302300071000f,0x888903b88388022281398111803880078000444481dc41c40111408c0088c01c4003c000222240ee20e20088a044600e20082001e00011112077107100445022300710021000f0000888903b88388022281118038800800020000444481dc41c141114088c01c400400010000222240ee20e020cce088a046000e2001e00011112077107010667044502230061000f0000888903b88380833382228038801080078000444481dc41c04199c1104088c01c4003c000222240ee20e020cce044600e20082001e00011112077107010665044502230071000f0000888903b88380833182228111803880078000444481dc41c0419141114088c01c4003c000222240ee20e020aaa088a044600e2001e00011112077107010545044502230071000f,0x888903b883a2822281118038801080078000444481dc41d141114088c01c400400010000222240ee20e8a088a044600e2002000040001111207710745044502230071001000010000888903b883a0822282208111803880078000444481dc41d041114088c01c40104003c000222240ee20e600e20088a044600e2001e00011112077107230710044502230071000f0000888903b88391838083338222803880078000444481dc41c8c1c04111409cc01c4003c000222240ee20e460e02088a046000e2001e00011112077107100667044502230071000f0000888903b88388023a82228111803880078000444481dc41c4011401114088c01c4003c000222240ee20e20088a0882044600e2001e00011112077107100445040502230071000f,0x888903b883a803a282228111803880078000444481dc41d401c401114088c01c4003c000222240ee20ea008a0088a044600e2001e00011112077107450741044502230071000f0000888903b883a2839182228111803880078000444481dc41d141c401114088c01c4003c000222240ee20e8a0e020882044600e2001e00011112077107450667044502230071000f0000888903b883a2823a82228111803880078000444481dc41d1411401114088c01c4003c000222240ee20e8a088a0882044600e2001e00011112077107450445040102230071000f0000888903b883a2822281398111803880078000444481dc41d14111408c0088c01c4003c000222240ee20e8a088a0446010000e2001e00011112077107450445022300710041000f,0x888903b983a2822281398111803880078000444481dcc1c8c1c04199c111401c4003c000222240ee60e460e02088a04e600e2001e00011112077307230701044502300071000f0000888903b98380833b82228111803880078000444481dcc1c04199c1114088c01c4003c000222240ee60e0208ea088a044600e2001e00011112077307010450044502230071000f0000888903b98380822282208111803880078000444481dcc1c0411140a00088c01c4003c000222240ee60e02088a04e6046000e2001e00011112077307010445027300710021000f0000888903b98380822281180111803880078000444481dcc1c041114088c01c40104003c000222240ee60e02088a044600e20020000800011112077107670745044502230071000f,0x888903ba83b8838802228111803880078000444481dd41dc41c041104088c01c4003c000222240eea0e8a0e46088a044600e2001e00011112077507010677044502230071000f0000888903ba8380833382228111803880078000444481dd41c0412001114088c01c4003c000222240eea0e0208ea088a044600e2001e00011112077507010475044502230041000f0000888903ba8380823a81118038802080078000444481dd41c0411141104088c01c4003c000222240eea0e02088a0460044600e2001e00011112077507010445022300800071000f0000888903ba838082228111803a803880078000444481dd41c041114088c01c40104003c000222240ee60ee20e8a088a044600e2001e00011112077307450723044502230071000f,0x888b03808222811181008038800800020000444481e001dc41d141114088c01c4003c000222240f000e020cce088a044600e2001e00011112078007010475044502230071000f0000888903c00380822282208111803880078000444481e001c04111409cc088c01c4003c000222240f000e02088a0446010000e2000800011112078007010445022300800041000f0000888903c00380822281118038802080078000444481e001c041114088c01c4008c003c000222240f000e02088a044600e20042001e00011112077707010677044502230071000f0000888903bb8380833382228111803880078000444481ddc1c0411d41114088c01c4003c000222240eee0e02088a04e6044600e2001e00011112077507710745044502230071000f,0x88b908890391838082228139803880078000445c844481c8c1c04111408c001c4003c000222e422240e020cce088a046000e2001e000111721112070104450273022300100004000088b9088903808222811180a0803880078000444c81dc41c041114088c01c40084003c000222640e8a0e02088a044600e20042001e00011132070106670445022300710021000f00008890088903b883a2822281118038800780004448044481d141c8c1114088c01c4003c0002224022240e460e020cce088a00e2001e00011120111207230701044502730071000f0000889008890380832282228111803880078000444581dc41c041114088c01c4004000100002222c0e460e02088a044600e200200008000111160701044502730223007100100004,0x899a08890380823a8222811800388007800044cd044481c0411d41114088c0104003c0002266822240e0208a0088a04e600e2001e00011334111207010445040102730071000f0000899a0889038082228139803880080002000044cd044481c041114088c020001c400100002266822240e02088a044600ea00e2001e0001133411120701044502010071001000040000899a038082228111808080388008000200004460044481c04199c1114088c01c4003c000222e422400e8a0e02088a044600e2001e00011172112007230701044502230071000f000088b908900380833382228111803880078000445c844481dc41c041114088c0104003c000222e422240ee20e02088a04460020000800011172111207230701066704450071000f,0x899a088903a283808222813980388007800044cd044481d141c04111408c001c4003c0002266822240e460e020cce088a00e2001e00011334111207230701044502730071000f0000899a0889038803808333822280388007800044cd044481c401c04111409cc01c4003c0002266822240e020cee08ea088a00e2001e00011334111207010677044502730071000f0000899a0889038083338300822280388007800044cd044481c04199c11d4111401c4003c0002266822240e020cce088a04e600e2001e00011334111207010667044500800071000f0000899a0889038083338222803880308007800044cd044481c04199c111401c40104003c0002266822240e020cce088a00e20042001e00011334111207010475044502730071000f,0x899a08b9038803808222811180388007800044cd045c81c04199c1114088c01c4003c0002266822e40e0208ea088a044600e2001e00011334117207010450044502230071000f0000899a08b9038082228200811180388007800044cd045c81c0411140c04088c01c4003c0002266822e40e02088a044600e20020000800011334112007710701044502230071000f0000899a089003a283808222811180388007800044cd044801c0411d41114088c01c4003c0002266822240ee60e02088a04e600e2001e00011334111207710701066704450071000f0000899a088903b883808222813980388007800044cd044481dc41c04111408c001c4003c0002266822240ece0e020cce088a00e2001e00011334111207450701066704450071000f,0x8aab088903808333811180388030800780004555844481c04199c088c01c40144003c00022aac22240e020cce044600e20082001e00011556111207010645044502230071000f00008aab0889038082b8822281118038800780004555844481c0415441114088c01c4003c00022aac22240e02088a04e6046000e2001e00011556111207010445026302230071000f00008aab088903808222811180b88038800780004555844481c041114088c01c4008c003c000226e8266822240e020cce088a00e2001e00011374111207230701044502730071000f0000899a08b9088903808333822280388007800044cd045c81dc41c041114088c01c4003c0002266822e40e8a0e02088a044600e2001e00011334117207230701044502230071000f,0x8aab099a0380822281118038802080078000455584cd01c041114088c01c400c4003c00022aac26680e02088a044600e20042001e00011556131207010445022302010071000f00008aab089003b88380822281118038800780004555844801c8c1c041114088c01c4003c00022aac22400e02088a04e6044600e2001e00011556112007010445022302010071000f00008aab088903b883a2822281118038800780004555844481dc41c401114088c01c4003c00022aac22240ee20e020882044600e2001e00011556111207450723044502230071000f00008aab088903918380833382228038800780004555844481c8c1c04111409cc01c4003c00022aac22240e460e02088a046000e2001e00011556111207010667022300800071000f,0x8abb08890380833382228111803880078000455d844481c04111408c0088c01c4003c00022aac26e826680e02088a044600e2001e00011556133411720701044502230071000f00008aab099a0889038082228139803880078000455584cd01dc41c041114088c01c4003c00022aac26680e8a0e02088a044600e2001e00011556133407230701044502230071000f00008aab099a0388038082228111803880078000455584cd01c0414041114088c01c4003c00022aac26680e0208ea088a044600e2001e00011556133407010445030102230071000f00008aab099a0380822281398111803880078000455584cd01c041114088c080401c4003c00022aac26680e02088a0446010000e2001e00011556133407010445022300710051000f,0x8b890889038802228111803880208007800045c4844481c04199c111408c001c4003c00022e2422240e020cce088a00e20042001e00011712111207010667022300710041000f00008b8908890380823a8222811180208007800045c4844481c0411141104088c01c4003c00022e2422240e02088a04e6046000e2001e00011712111207010445026302230071000f00008b890889038082228111804000388002000045c4844481c041114088c02000104003c00022e2422240e02088a044600ea00e2001e00011712111207010445022300710041000f00008abb0aab099a038082228111803880078000455d84cd045c81c041114088c01c4003c00022aec26680e0208ea088a044600e2001e00011576111207010677044502230071000f,0x8b89088903a282228111804000388007800045c4844481d141114088c01c40104003c00022e2422240e8a088a044600e20042001e00011712111207410445022300710041000f00008b890889039183808333822280388007800045c4844481c8c1c04111409cc01c4003c00022e2422240e460cce088a044600e2001e00011712111207230475044502230071000f00008b890889039182280222811180388007800045c4844481c8c111409cc088c01c4003c00022e2422240e46088a0446010000e2001e00011712111207230445022300710041000f00008b890889039182228111803880080002000045c4844481c40199c1114088c01c4003c00022e2422240e2008ea088a044600e2001e00011712111207100445027302230071000f,0x8b89088903b883918222811180388007800045c4844481dc4199c1114088c01c4003c00022e2422240ee208ea088a044600e2001e00011712111207710450044502230071000f00008b89088903b882228220811180388007800045c4844481dc4111408c0088c01c4003c00022e2422240ee2088a044600e20082001e00011712111207710445022300710021000f00008b89088903b882228111803880080002000045c4844481d9c1c8c1114088c01c4003c00022e2422240ece0cce088a044600e2001e00011712111207450723044502230071000f00008b89088903a283338222811180388007800045c4844481d1411d41114088c01c4003c00022e2422240e8a088a04e6044600e2001e00011712111207450445023002230071000f,0x8b8908b9038082280222811180388007800045c4845c81c04111409cc088c01c4003c00022e2422e40e02088a0460044600e2001e00011712117207010445022302010071000f00008b8908b9038082228111803880208007800045c4845c81c041114088c01c40084003c00022e2422e40e02088a044600e20020000800011712115207010445022300710041000f00008b890890038083338222811180388007800045c4844801c0411d41114088c01c4003c00022e2422400e02088a04e6044600e2001e00011712112007010445022300710041000f00008b89088903ba83b88222811180388007800045c4844481dd411d41114088c01c4003c00022e2422240ee60e46088a044600e2001e00011712111207710745044502230071000f,0x8b9a08b9039183808222811180388007800045cd044481d141c8c1114088c01c4003c00022e6822240e460e020cce088a00e2001e00011734111207230701044502730071000f00008b9a08890380823a8222811180388007800045c4855d845c81c041114088c01c4003c00022e242aac26680e02088a044600e2001e00011712155611720701044502230071000f00008b890aab088903b88222811180388007800045c48555844481c8c1114088c01c4003c00022e24266822e40e02088a044600e2001e00011712133411120701066704450071000f00008b8908b903a283808222811180388007800045c4845c81c8c1c041114088c01c4003c00022e2422e40e020cce088a044600e2001e00011712117207010475044502230071000f,0x8bab0b8908b903808222811180388007800045d585c4844481dc41114088c01c4003c00022eac2e2422240e46088a044600e2001e00011756155613340701044502230071000f00008bab0aab088903918222811180388007800045d5844481dc41d141114088c01c4003c00022eac22240e8a0e46088a044600e2001e00011756111207010667044502230071000f00008bab0889038083228222811180388007800045d5844481c04111408c0088c01c4003c00022ea422240e82088a044600e20082001e00011752111207010445022300710041000f00008b9a0b8908b903808222811180388007800045cd05c4844481dc41114088c01c4003c00022e682e2422240e8a088a044600e2001e00011734171211120701066704450071000f,0x888903880380822281398111803880080002444481c141c04111409cc088c01c40040001222240e020cce0c02088a0446010000e2001f11120701066706010445022300710061000f888903808333830082228111803880208007c44481c0411141004088c080401c40104003e22240e02088a04e60446020200e20020000800011778133411720701044502230071000f00008bbc099a088903808222813980388007800045de044481c8c1c04199c111401c4003c00022ef022240e020cce088a00e20042001e00011778111207010667022300710041000f00008bb90b89088903a28222811180388007800045dc85c4844481c8c1114088c01c4003c00022ee422240ee20e8a088a044600e2001e00011772111207010667044502230071000f,0x888903918380822281398111803880080002444481c8c1c041114088c020001c40114003e22240e460e02088a0446010000e200200009111207230701044502230075007100100004888903918380822281118038802080080002444481c401c0419dc11d41114088c01c4003e22240e200e020cee088a04e6044600e2001f11120710070106670475044502230071000f888903880380833382228139811180388007c44481c401c04199c1114088c020001c4003e22240e200e020cce088a044600e200c2001f11120710070106670445022300710041000f888903880380823a82228139811180388007c44481c401c0411d4111408c0088c01c4003e22240e200e0208a0088a04e6044600e2001f11120710070104450405027302230071000f,0x888903918380824002280222811180388007c44481c8c1c0411d411401114088c01c4003e22240e460e0208ea088a0842044600e2001f11120723070104750445040102230071000f888903918380823a82228139811180388007c44481c8c1c0411d4111408c0088c01c4003e22240e460e0208ea088a0446010000e2001f11120723070104750445022300710041000f888903918380823a82228111803880108007c44481c8c1c0411d41114088c01c40040001222240e460e0208ea088a044600e200200005111207230701047504450223007100100001888903918380822802228139811180388007c44481c8c1c0411401114088c020001c4003e22240e460e0208a0088a044600e20082001f11120723070104450401022300710041000f,0x888903a28380822281398111803880080000c44481d141c041114098c088c01c40104003e22240e8a0e02088a04600446010000e2001f11120745070104450230022300710041000f888903a28380822281118100803880208007c44481d141c041114088c020001c4008c003e22240e820e020cce088a044600e20082001f11120730072307010475044502230071000f888903980380823a82228118011180388007c44481c8c1c401c0411d41114088c01c4003e22240e460e020cee08ea088a044600e2001f11120723070106670475044502230071000f888903918380833382228111804000388007c44481c8c1c04199c1114088c01c40184003e22240e460e020cce088a044600e20082001f11120723070104800475044502230071000f,0x888903a28380833382228111804000388007c44481d141c04199c1114088c01c40184003e22240e8a0e020cce088a044600e20082001f11120745070104750445027302230071000f888903a28380823a82228118011180388007c44481d141c041140111409cc088c01c4003e22240e8a0e02088a080204e6044600e2001f11120745070104450280027302230071000f888903a28380822281400111804000388007c44481d141c04111409cc0904088c01c4003e22240e8a0e02088a04e60460044600e2001f11120745070104450273022300800071000f888903a28380822281398111803880208007c44481d141c04111409cc088c01c40084003e22240e8a0e02088a04e6044600e200200009111207450701044502730223007100100002,0x888903b383808333823a8222811180388007c44481d9c1c04199c111409cc088c01c4003e22240ece0e020cce088a0446010000e2001f11120767070106670445022300710061000f888903b38380833382228111803880208007c44481d841c04199c1114088c01c40184003e22240ea00e8a0e02088a04e6044600e2001f11120750070104500445027302230071000f888903a283918380823a8222811180388007c44481d141c8c1c041114088c020001c4003e22240e8a0e460e02088a044600e20082001f11120745071007010445027302230071000f888903a28380833b823a8222811180388007c44481d141c0419dc111409cc088c01c4003e22240e8a0e020cce08ea088a044600e2001f11120745070106670445027302230071000f,0x888903b88380823a82228139811180388007c44481dc41c0411d4111408c0088c01c4003e22240ee20e0208a0088a04e6044600e2001f11120771070104500445023002230071000f888903b88380822282208139811180388007c44481dc41c041114110408c0088c01c4003e22240ee20e02088a04e6044600e200200009111207710701044502300223007100100004888903b88380822281138111803880080002444481dc41c041114088c088401c40040001222240ee20e02088a0446040200e20020000911120767074507010445027302230071000f888903b383918380823a8222811180388007c44481d9c1c8c1c041114088c020001c4003e22240ece0e460e02088a044600e200c2001f11120767072307010445022300710041000f,0x888903b88380833383308222811180388007c44481dc41c04199c11d41114088c01c4003e22240ee20e020cce08a0088a044600e2001f11120771070106670445044102230071000f888903b88380833382228200811180388007c44481dc41c04199c111409cc088c01c4003e22240ee20e020cce088a0460044600e2001f11120771070106670445022300800071000f888903b88380833382228111803880308007c44481dc41c04199c1114088c01c40104003e22240ee20e020cce088a044600e20042001f111207710701066704450223007100100006888903b88380833382228111803880080002444481dc41c04199c1114088c01c40040000a22240ee20e020cce088a044600e20020000311120771070106630445044102230071000f,0x888903b98380833382228139811180388007c44481dcc1c0411d4111409cc088c01c4003e22240ee60e0208a0088a04e6044600e2001f11120773070104450441027302230071000f888903b98380822281398111803880080002444481dc41d9c1c04199c1114088c01c4003e22240ee20e8a0e020cce088a044600e2001f11120771074507010445023002230071000f888903b88391838082280222811180388007c44481dc41c8c1c0411141104088c01c4003e22240ee20e460e02088a044600e20020000911120771071007010667044502230071000f888903b88380833b83338222811180388007c44481dc41c0419dc11d41114088c01c4003e22240ee20e020ce00cce088a044600e2001f11120771070106700450044502230071000f,0x888903c003b8838083338222811180388007c44481e001c04199c1114088c020001c4003e22240eee0ee20e020cce088a044600e2001f11120777074507010445027302230071000f888903bb83918380823a8222811180388007c44481ddc1c0419dc11d41114088c01c4003e22240eee0e020cee088a04e6044600e2001f11120775077107010445023002230071000f888903ba8380833b823a8222811180388007c44481dd41c04199c11d41114088c01c4003e22240eea0e0208ea088a04e6044600e2001f11120775070104750445023002230071000f888903b98391838082280222811180388007c44481dcc1c8c1c0411141104088c01c4003e22240ee60e460e02088a044600e20020000911120773070106770445027302230071000f,0x8b8908890380823a82228118011180388007c5c4844481c041140111409cc088c01c4003e2e2422240e02088a04e6044600e20020000915561112077107010445023002230071000f8aab08890391838082228111804000388007c555844481c8c1c041114088c01c40144003e2aac22240e460e02088a044600e20082001f15561112071007010445027302230071000f899a088903b883808222811180388008000244cd044481d141c041114088c020001c4003e266822240e8a0e02088a044600e20082001f11721112074507010445023002230071000f88b9088903918380822281118038800800024448044481dc41c04199c1114088c01c4003e224022240e8a0e02088a04e6044600e2001f11201112072307010475044502230071000f,0x45c4844481c04199c1114088c020001c4003e2e2422240e020cce088a044600e200c2001f17121112070106670445022300710041000f]

def layer8 : Array Nat := #[0x88990380822281118038800780000000444801c041114088c01c4000400000002222c0e02088a044600e2001e0000000111140701044502230071000f00000000888903a2820081118038800780000000444481d041114088c01c4003c0000000222240e22088a044600e2001e0000000111120702044502230071000f0000000088890380831182228038800780000000444481c0411d4088c0104003c0000000222240e0208a0044600e200080000000111120701044502730021000f0000000088890380822281198038800780000000444481c04111408c001c400080000000222240e02088a044e00e2001e0000000111120701044502240071000f,0x88890380822281118040003880020000444481c041114088c02000104003c000222240e02088a044600ea00e2001e0001111207010445022300730071000f000088890380822281118039003880078000444481c041114088c01c40184003c000222240e02088a044600e200a2001e0001111207010445022300710050000f000088890380822281118038802280078000444481c041114088c01c40104003c000222240e02088a044600e20060001e0001111207010445022300710023000f000088890380822281118038801080078000444481c041114088c01c400400018000222240e02088a044600e20020000a00011112070104450223007100100004,0x88890380822802228111803880020000444481c041140088c01c400400010000222240e02088e088a044600e2001e0001111207010446044502230071000f000088890380822282208111803880078000444481c0411141014088c01c4003c000222240e02088a0802044600e2001e0001111207010445028002230071000f000088890380822281398118003880078000444481c04111409cc01c40084003c000222240e02088a04c6044600e2001e00011112070104450230022300710002000088890380822281138038800800020000444481c041114088c084001c4003c000222240e02088a044602e200e2001e0001111207010445022301100071000f,0x88890391838082228139803880078000444481c8c1c04111408c001c4003c000222240e020cee088a044600e2001e0001111207010670044502230071000f000088890380833382228118003880078000444481c04199c111401c40084003c000222240e020cce044600e20082001e0001111207010645044502230071000f000088890380831182228200803880078000444481c0415141114088c01c4003c000222240e020900088a044600e2001e0001111207010475044502230041000f000088890380823a81118038802080078000444481c0411c41114088c01c4003c000222240e0208ca088a044600e2001e0001111207010455044502230071000f,0x899a088903808222813980388007800044cd044481c04111408c001c4003c0002230022240e02088a044600e2001e0001117211200701044502230071000f000088990380822281118038801080078000444581c041114088c01c400400010000222240f000e02088a044600e2001e0001111207710745044502230071000f0000888903b8838802228111803880078000444481d9c1c041114088c01c4003c000222240ea00e02088a044600e2001e0001111207450723044502230071000f0000888903a2822282008111803880078000444481d041114088c01c40104003c000222240e600e02088a044600e2001e0001111207230701066704450071000f,0x88890380822281118038802080080000c44481c041114088c01c400c00084003e22240e02088a044600e20042002000091112070104450223007100210010000288890380822281118038801080080000800045c4845c81c041114088c01c4003c00022e2422400e02088a044600e2001e0001171211120771044502230071000f00008b89088903a28222811180388007800045c4844481c8c1114088c01c4003c00022e2422240e20088a044600e2001e0001155613340701044502230071000f00008aab089003808222811180388007800044cd045c81c041114088c01c4003c0002266822400e02088a044600e2001e0001133411120701066704450071000f,0x88890380822281180111803880080002444481c041114089c088c01c40040001222240e02088a0446040200e20082001f1112070104450223020100710010000488890380822281118100803880080001444481c041114088c040401c40040001222240e02088a0446010000e2008a001f1112070104450223008000710041000f88890380822281118040003880118007c44481c041114088c020001c40084003e22240e02088a0446010000e2002000091112070104450223007500710010000488890380822281118038802800208007c44481c041114088c01c401040084003e22240e02088a044600e200820020000911120701044502230071004100100002,0x88890380822282008111804000388007c44481c0411141004088c01c40104003e22240e02088a0802044600e20042001f1112070104450280027302230071000f88890380822281400111804000388007c44481c04111409cc08c0088c01c4003e22240e02088a04e60446010000e2001f1112070104450273022300710041000f88890380822281398111803880108007c44481c04111409cc088c01c40040001222240e02088a04e6044600e2002000051112070104450273022300710010000188890380822281318111803880208007c44481c04111408c0088c020001c4003e22240e02088a0460044600e20082001f1112070104450230022300710021000f,0x88890380823a82228118011180388007c44481c0411d41114088c020001c4003e22240e0208ea088a044600e20082001f1112070104750445022300710021000f88890380823a82228111803880080002444481c0411d41114088c01c40040000a22240e0208ea088a044600e2002000031112070104710445040102230071000f88890380823282228111803880108007c44481c041140111409cc088c01c4003e22240e0208a0088a0460044600e2001f1112070104500445022300800071000f88890380822802228111803880208007c44481c0411401114088c01c40084003e22240e02088a080204e6044600e2001f1112070104450401023002230071000f,0x88890380833382228200811180388007c44481c04199c111409cc088c01c4003e22240e020cce088a0460044600e2001f1112070106670445022300800071000f88890380833382228111803880308007c44481c04199c1114088c01c40104003e22240e020cce088a044600e20042001f1112070106670445022300710010000688890380833382228111803880080002444481c04199c1114088c01c40040000a22240e020cce088a044600e2002000031112070104800475044502230071000f88890380824002280222811180388007c44481c0411d411401114088c01c4003e22240e0208ea088a0802044600e2001f1112070104750445027302230071000f,0x88890388038082280222811180388007c44481c401c0411141014088c01c4003e22240e200e02088a04e6044600e2001f1112071007010445023002230071000f88890388038082228111804000388007c44481c401c041114088c01c40104003e22240e200e02088a044600e20042001f1112071007010445022300710010000488890382838082228111803880080002444481c0419dc199c1114088c01c4003e22240e020cee08ea088a044600e2001f1112070106770445027302230071000f88890380833803338222811180388007c44481c0419c011401114088c01c4003e22240e020cce08ea088a044600e2001f1112070106670450044502230071000f,0x888903a2838082228111803880108007c44481d141c041114088c01c40040001222240e8a0e02088a044600e20020000511120745070104450223007100100001888903a0838082228111803880208007c44481cc01c401c041114088c01c4003e22240e600e02088a0460044600e2001f1112072307010475044502230071000f88890391838082280222811180388007c44481c8c1c04111408c0088c01c4003e22240e460e02088a0446010000e2001f1112072307010445022300710041000f88890391838082228111803880080002444481c8c1c041114088c01c40040000a22240e200e020cce088a044600e2001f1112071007010475044502230071000f,0x888903b8838082228111803880080002444481dc41c041114088c01c40040000a22240ece0e8a0e02088a044600e2001f1112076707010667044502230071000f888903a803a283808222811180388007c44481d401c401c041114088c01c4003e22240ea00e0208a0088a044600e2001f1112074507100701044502230071000f888903a2838083338222811180388007c44481d141c0411d41114088c01c4003e22240e8a0e0208a0088a044600e2001f1112074507010445040102230071000f888903a2838082228139811180388007c44481d141c04111408c0088c01c4003e22240e8a0e02088a0446010000e2001f1112074507010445022300710041000f,0x88a90889038082228111803880208007c448044481d141c041114088c01c4003e224022240e020cce088a044600e2001f1120111207010475044502230071000f88900889038082228139811180388007c448044481c041114088c01c40104003e224022240e02088a044600e20042001f1112078007010445022300800071000f888903ba8380823a8222811180388007c44481dc41c04199c1114088c01c4003e22240ee20e0208ea088a044600e2001f1112077107010450044502230071000f888903b8838082228220811180388007c44481dc41c04111408c0088c01c4003e22240ee20e02088a0446010000e2001f1112077107010445022300710041000f,0x8b890889038082228111803880208007c5c4844481c041114088c01c4004000122aec22240e0208ea088a044600e2001f1556111207100701044502230071000f8aab0889038083338222811180388007c555844481c0411d41114088c01c4003e2aac22240e02088a0460044600e2001f1556111207010445022300800071000f8aab0889038082228111803880288007c555844481c041114088c01c40104003e266822240e02088a0446010000e2001f1334111207010445022300710041000f899a0889038082228111803880080002445c844481c04111408c0088c01c4003e22e422240e02088a044600e20082001f11721112070104450223007100100004,0x8bbc0889038083338222811180388007c5c4844481c0411401114088c01c4003e2e2422240e02088a0460044600e2001f1712111207010445022300800071000f]

def layer9 : Array Nat := #[0x4448044481c041114088c01c4003e22240e8a0e02088a044600e2001f111207100701044502230071000f8889038083338222811180388007c44481c0411d41114088c01c4003e22240e0208a0088a044600e2001f111207010445040102230071000f8889038082228139811180388007c44481c04111408c0088c01c4003e22240e02088a0446010000e2001f111207010445022300710041000f8889038082228111803880108007c44481c041114088c01c40040001222240e02088a044600e2002000051112070104450223007100100001]

def layer10 : Array Nat := #[0x111120701044502230071000f]

def widths : Array Nat := #[1,1,65,81,97,113,129,145,129,113,97]

def counts : Array Nat := #[0,0,8,91,373,1272,2483,1523,244,15,1]

def tables : Array (Array Nat) := #[layer0,layer1,layer2,layer3,layer4,layer5,layer6,layer7,layer8,layer9,layer10]

end PEqualNP.Outside.L_clb_146.Residual

namespace PEqualNP.Outside.L_clb_146.Residual

def poolCount (n : Nat) := counts.getD n 0

def codeAt (n i : Nat) : Nat :=
  let width := widths.getD n 1
  let block := (tables.getD n #[]).getD (i/16) 0
  (block >>> ((i%16)*width)) &&& ((1 <<< width)-1)

def unpackState : Nat → Nat → List V
  | 0, _ => []
  | fuel+1, key =>
    if key = 0 then [] else
      BitVec.ofNat 16 key :: unpackState fuel (key/65536-1)

def stateAt (n i : Nat) : List V := unpackState 16 (codeAt n i)

def lookupBound (test : Nat → Bool) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel+1, lo, hi =>
    if lo < hi then
      let mid := (lo+hi)/2
      if test mid then lookupBound test fuel lo mid
      else lookupBound test fuel (mid+1) hi
    else lo

def locate (n key : Nat) : Nat :=
  lookupBound (fun i => decide (key ≤ codeAt n i)) 16 0 (poolCount n)

lemma unpack_encode (xs : List V) (fuel : Nat) (h : xs.length ≤ fuel) :
    unpackState fuel (encodeWords xs) = xs := by
  induction fuel generalizing xs with
  | zero =>
    have e : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    rfl
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      have bound : x.toNat < 65536 := x.isLt
      let t := encodeWords xs
      have pos : (t+1)*65536 + x.toNat ≠ 0 := by omega
      have tail : ((t+1)*65536 + x.toNat)/65536 - 1 = t := by omega
      have head : BitVec.ofNat 16 ((t+1)*65536 + x.toNat) = x := by
        apply BitVec.eq_of_toNat_eq
        change ((t+1)*65536+x.toNat) % 65536 = x.toNat
        omega
      change unpackState (n+1) ((t+1)*65536+x.toNat) = x :: xs
      rw [unpackState, if_neg pos, tail, head, ih xs (by simpa using h)]

lemma insert_length (x : V) (xs : List V) : (insertWord x xs).length = xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons y ys ih => simp only [insertWord]; split <;> simp [ih]

lemma sorted_length (xs : List V) : (sortedWords xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons y ys ih => simp [sortedWords,insert_length,ih]

lemma equal_state {xs : List V} {n i : Nat} (len : xs.length ≤ 16)
    (eq : pack xs = codeAt n i) : xs.toFinset = (stateAt n i).toFinset := by
  rw [stateAt, ← eq, pack, unpack_encode _ _ (by simpa [sorted_length] using len)]
  ext w
  simp only [List.mem_toFinset,mem_sortedWords]

end PEqualNP.Outside.L_clb_146.Residual

namespace PEqualNP.Outside.L_clb_146.Residual

def compactHit (n : ℕ) (xs : List V) : Bool :=
  decide (xs.length ≤ 16) && allRen.any fun f =>
    let key := pack (xs.map f)
    let i := locate n key
    decide (i < poolCount n) && key == codeAt n i

def LayerDead (n : ℕ) : Prop :=
  ∀ i, i < poolCount n → ¬ Live n (stateAt n i).toFinset

lemma compactHit_sound {n : ℕ} {xs : List V}
    (hit : compactHit n xs = true) (dead : LayerDead n) : ¬ Live n xs.toFinset := by
  intro live
  obtain ⟨len,hit⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨f, hf, ok⟩ := List.any_eq_true.mp hit
  obtain ⟨hi, eq⟩ := Bool.and_eq_true_iff.mp ok
  let i := locate n (pack (xs.map f))
  have here : i < poolCount n := of_decide_eq_true hi
  have same : (xs.map f).toFinset = (stateAt n i).toFinset :=
    equal_state (by simpa using (of_decide_eq_true len : xs.length ≤ 16)) (eq_of_beq eq)
  have renamed := live_rename (valid_all_ren f hf) live
  have map_set : (xs.map f).toFinset = xs.toFinset.image f := by ext x; simp
  exact dead i here (by rw [← same, map_set]; exact renamed)

def compactReject (n : ℕ) (xs : List V) : Bool :=
  tooFew n xs ||
    match n with
    | 0 => !terminal xs
    | 1 => !(terminal xs || leafGate xs)
    | k+2 => compactHit (k+2) xs

lemma compactReject_sound {n : ℕ} {xs : List V} (nd : xs.Nodup)
    (ok : compactReject n xs = true) (dead : LayerDead n) : ¬ Live n xs.toFinset := by
  intro live
  rcases Bool.or_eq_true_iff.mp ok with few | other
  · exact too_few_sound nd few live
  · cases n with
    | zero =>
      change (!terminal xs) = true at other
      rw [terminal_complete live] at other
      contradiction
    | succ n =>
      cases n with
      | zero =>
        change (!(terminal xs || leafGate xs)) = true at other
        rw [leaf_complete live] at other
        contradiction
      | succ k => exact compactHit_sound other dead live

def certRow (n i : ℕ) : Bool :=
  let xs := stateAt n i
  decide xs.Nodup &&
    match n with
    | 0 => !terminal xs
    | 1 => !(terminal xs || leafGate xs)
    | k+2 => !terminal xs && (branches (k+1) xs).all (compactReject (k+1))

lemma certRow_sound {n i : ℕ} (ok : certRow n i = true)
    (prev : 0 < n → LayerDead (n-1)) : ¬ Live n (stateAt n i).toFinset := by
  intro live
  obtain ⟨nd, checked⟩ := Bool.and_eq_true_iff.mp ok
  have distinct : (stateAt n i).Nodup := of_decide_eq_true nd
  cases n with
  | zero =>
    change (!terminal (stateAt 0 i)) = true at checked
    rw [terminal_complete live] at checked
    contradiction
  | succ n =>
    cases n with
    | zero =>
      change (!(terminal (stateAt 1 i) || leafGate (stateAt 1 i))) = true at checked
      rw [leaf_complete live] at checked
      contradiction
    | succ k =>
      obtain ⟨notTerm, children⟩ := Bool.and_eq_true_iff.mp checked
      rcases branches_complete distinct live with term | ⟨ys, hys, nd', live'⟩
      · rw [term] at notTerm
        contradiction
      · exact compactReject_sound nd' (List.all_eq_true.mp children ys hys)
          (prev (by omega)) live'

def certBlock (n start count : ℕ) : Bool :=
  (List.range count).all fun j => certRow n (start+j)

def RowsChecked (n lo hi : ℕ) : Prop :=
  ∀ i, lo ≤ i → i < hi → certRow n i = true

lemma checkedChunk {n start count : ℕ} (h : certBlock n start count = true) :
    RowsChecked n start (start+count) := by
  intro i hlo hhi
  have hj : i-start ∈ List.range count := List.mem_range.mpr (by omega)
  have ok := List.all_eq_true.mp h (i-start) hj
  simpa only [Nat.add_sub_of_le hlo] using ok

lemma checkedJoin {n lo mid hi : ℕ} (left : RowsChecked n lo mid)
    (right : RowsChecked n mid hi) : RowsChecked n lo hi := by
  intro i hlo hhi
  by_cases h : i < mid
  · exact left i hlo h
  · exact right i (by omega) hhi

lemma deadZero (checked : RowsChecked 0 0 (poolCount 0)) : LayerDead 0 := by
  intro i hi
  exact certRow_sound (checked i (Nat.zero_le _) hi) (by omega)

lemma deadSucc {n : ℕ} (prev : LayerDead n)
    (checked : RowsChecked (n+1) 0 (poolCount (n+1))) : LayerDead (n+1) := by
  intro i hi
  exact certRow_sound (checked i (Nat.zero_le _) hi) (fun _ => prev)

lemma initialExclusion (dead : LayerDead 10) (indexOk : 0 < poolCount 10)
    (same : pack (stateAt 10 0) = pack core) : ¬ Live 10 base := by
  intro live
  exact dead 0 indexOk (by rw [pack_eq same]; exact live)

end PEqualNP.Outside.L_clb_146.Residual

namespace PEqualNP.Outside.L_clb_146.Residual

def cutUnion : List Cut → Cut
  | [] => 0
  | c :: cs => c ||| cutUnion cs

lemma cutUnion_map (xs : List V) : cutUnion (xs.map cutCode) = cuts xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [cutUnion, cuts, ih]

-- One backward pass records the union strictly to the right of each wire.
def cacheTails : List Cut → Cut × List (Cut × Cut)
  | [] => (0,[])
  | c :: cs =>
    let t := cacheTails cs
    (c ||| t.1, (c,t.1) :: t.2)

lemma cacheTails_union (cs : List Cut) : (cacheTails cs).1 = cutUnion cs := by
  induction cs with
  | nil => rfl
  | cons x xs ih => simp [cacheTails, cutUnion, ih]

def cachePrivate (pre : Cut) : List (Cut × Cut) → List Cut
  | [] => []
  | (c,tail) :: more => (c &&& ~~~(pre ||| tail)) :: cachePrivate (pre ||| c) more

lemma cachePrivate_spec (xs : List V) (pre : Cut) :
    cachePrivate pre (cacheTails (xs.map cutCode)).2 =
      (singles xs).map (fun (x,r) => cutCode x &&& ~~~(pre ||| cuts r)) := by
  induction xs generalizing pre with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, cacheTails, cachePrivate, cacheTails_union, cutUnion_map,
      singles, List.map_map, Function.comp_def, ih]
    congr 1
    apply List.map_congr_left
    rintro ⟨y,r⟩ _
    change _ &&& ~~~((pre ||| cutCode x) ||| cuts r) = _ &&& ~~~(pre ||| (cutCode x ||| cuts r))
    rw [BitVec.or_assoc]

def cachedFew (n : ℕ) (cs : List Cut) : Bool :=
  (n+2 < cs.length) || hasClique (n+2-cs.length+1)
    ((cachePrivate 0 (cacheTails cs).2).filter mixedCheck)

lemma cachedFew_spec (n : ℕ) (xs : List V) : cachedFew n (xs.map cutCode) = tooFew n xs := by
  have pool : cachePrivate 0 (cacheTails (xs.map cutCode)).2 =
      (singles xs).map (fun (x,r) => cutCode x &&& ~~~cuts r) := by
    rw [cachePrivate_spec]
    apply List.map_congr_left
    rintro ⟨x,r⟩ _
    exact congrArg (fun c : Cut => cutCode x &&& ~~~c) (BitVec.zero_or : 0 ||| cuts r = cuts r)
  simp only [cachedFew, tooFew, uniquePool, List.length_map, pool]

abbrev Tagged := V × Cut
def tag (x : V) : Tagged := (x,cutCode x)

lemma singles_map {α β : Type} (f : α → β) (xs : List α) :
    singles (xs.map f) = (singles xs).map (fun (x,r) => (f x, r.map f)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, singles, ih, List.map_map]; rfl

lemma pairs_map {α β : Type} (f : α → β) (xs : List α) :
    pairs (xs.map f) = (pairs xs).map (fun (x,y,r) => (f x, f y, r.map f)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, pairs, ih, singles_map, List.map_map, List.map_append]; rfl

def taggedBranchesUsing (make : V → Tagged) (n : ℕ) (xs : List Tagged) : List (List Tagged) :=
  (pairs xs).flatMap fun (x,y,r) =>
    let d := cutUnion (r.map Prod.snd)
    [x.1 &&& y.1, x.1 ||| y.1].flatMap fun z =>
      if z == 0 || z == BitVec.allOnes 16 || xs.any (fun w => z == w.1) then [] else
      let wz := make z
      let c := d ||| wz.2
      let t := wz :: r
      let ok := fun (l : ℕ) (mask : Cut) => l ≤ n+2 && mask == BitVec.allOnes 54
      (if ok t.length c then [t] else []) ++
      (if ok (t.length+1) (c ||| x.2) then [wz :: x :: r] else []) ++
      (if ok (t.length+1) (c ||| y.2) then [wz :: y :: r] else []) ++
      (if ok (t.length+2) (c ||| x.2 ||| y.2) then [wz :: x :: y :: r] else [])

def taggedBranches := taggedBranchesUsing tag

lemma tag_contains (xs : List V) (z : V) :
    (xs.map tag).any (fun w => z == w.1) = xs.contains z := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.any_cons, List.contains_cons, ih]; rfl

lemma taggedBranches_spec (n : ℕ) (xs : List V) :
    taggedBranches n (xs.map tag) = (branches n xs).map (List.map tag) := by
  simp only [taggedBranches, taggedBranchesUsing, branches, pairs_map, List.flatMap_map, List.map_flatMap]
  apply congrArg (fun f => (pairs xs).flatMap f)
  funext p
  obtain ⟨x,y,r⟩ := p
  simp only [List.map_map]
  apply congrArg (fun f => [x &&& y, x ||| y].flatMap f)
  funext z
  rw [tag_contains]
  split
  · rfl
  · have ec : cutUnion (r.map (Prod.snd ∘ tag)) = cuts r := cutUnion_map r
    have sndTag (v : V) : (tag v).2 = cutCode v := rfl
    simp only [List.map_append, List.length_cons, List.length_map, ec, sndTag]
    split <;> split <;> split <;> split <;> rfl

def taggedReject (hitFirst : Bool) (n : ℕ) (xs : List Tagged) : Bool :=
  let v := xs.map Prod.fst
  let f := fun _ : Unit => cachedFew n (xs.map Prod.snd)
  let h := fun _ : Unit =>
    match n with
    | 0 => !terminal v
    | 1 => !(terminal v || leafGate v)
    | k+2 => compactHit (k+2) v
  if hitFirst then h () || f () else f () || h ()

lemma tagFst (xs : List V) : (xs.map tag).map Prod.fst = xs := by
  rw [List.map_map]
  exact List.map_id xs

lemma tagSnd (xs : List V) : (xs.map tag).map Prod.snd = xs.map cutCode := by
  rw [List.map_map]; rfl

lemma taggedReject_spec (first : Bool) (n : ℕ) (xs : List V) :
    taggedReject first n (xs.map tag) = compactReject n xs := by
  rcases n with _ | (_ | k) <;> cases first <;>
    simp only [taggedReject, compactReject, tagFst, tagSnd, cachedFew_spec,
      Bool.false_eq_true, ↓reduceIte, Bool.or_comm]

def cachedRow (hitFirst : Bool) (n i : ℕ) : Bool :=
  let xs := stateAt n i
  decide xs.Nodup &&
    match n with
    | 0 => !terminal xs
    | 1 => !(terminal xs || leafGate xs)
    | k+2 => !terminal xs && (taggedBranches (k+1) (xs.map tag)).all (taggedReject hitFirst (k+1))

lemma cachedRow_eq (first : Bool) (n i : ℕ) : cachedRow first n i = certRow n i := by
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => rfl
    | succ k =>
      simp only [cachedRow, certRow, taggedBranches_spec, List.all_map, Function.comp_def,
        taggedReject_spec]

def cachedBlock (first : Bool) (n start count : ℕ) : Bool :=
  (List.range count).all (fun j => cachedRow first n (start+j))

lemma cachedChunk {first : Bool} {n start count : ℕ}
    (h : cachedBlock first n start count = true) : RowsChecked n start (start+count) := by
  apply checkedChunk
  simpa only [certBlock, cachedBlock, cachedRow_eq] using h

end PEqualNP.Outside.L_clb_146.Residual

namespace PEqualNP.Outside.L_clb_146.Residual

def packedNibble (k : ℕ) (t : BitVec 4) : Cut × Cut :=
  let v := k >>> (108*t.toNat)
  (BitVec.ofNat 54 v, BitVec.ofNat 54 (v >>> 54))

def pkNib0 : ℕ := 0xf0f0f084210840000000007fff0e0e0e084210840000000007fe00d0d0d084210840000000007c1f0c0c0c084210840000000007c000b0b0b0842108400000000003ff0a0a0a0842108400000000003e009090908421084000000000001f080808084210840000000000000070707000000000000000007fff060606000000000000000007fe0050505000000000000000007c1f040404000000000000000007c000303030000000000000000003ff0202020000000000000000003e001010100000000000000000001f000000000000000000000000000
lemma pkNib0_ok : ∀ t : BitVec 4, packedNibble pkNib0 t =
    (chunk tableSource 0 t, chunk tableDestination 0 t) := by decide +kernel

def pkNib1 : ℕ := 0x303030108421080003fc1ff8000202020108421080003fc1f00000101010108421080003fc00f8000000000108421080003fc0000000303030000000000000001ff8000202020000000000000001f000001010100000000000000000f8000000000000000000000000000000303030108421080003fc1ff8000202020108421080003fc1f00000101010108421080003fc00f8000000000108421080003fc0000000303030000000000000001ff8000202020000000000000001f000001010100000000000000000f8000000000000000000000000000000
lemma pkNib1_ok : ∀ t : BitVec 4, packedNibble pkNib1 t =
    (chunk tableSource 1 t, chunk tableDestination 1 t) := by decide +kernel

def pkNib2 : ℕ := 0x4040406318c633fffc03e0000000000006318c633fffc00000000040404042108423fc0003e00000000000042108423fc000000000004040402108421003fc03e0000000000002108421003fc00000000040404000000000000003e0000000000000000000000000000000004040406318c633fffc03e0000000000006318c633fffc00000000040404042108423fc0003e00000000000042108423fc000000000004040402108421003fc03e0000000000002108421003fc00000000040404000000000000003e000000000000000000000000000000000
lemma pkNib2_ok : ∀ t : BitVec 4, packedNibble pkNib2 t =
    (chunk tableSource 2 t, chunk tableDestination 2 t) := by decide +kernel

def pkNib3 : ℕ := 0x808080842108400000000000000000000000000000000000000000808080842108400000000000000000000000000000000000000000808080842108400000000000000000000000000000000000000000808080842108400000000000000000000000000000000000000000808080842108400000000000000000000000000000000000000000808080842108400000000000000000000000000000000000000000808080842108400000000000000000000000000000000000000000808080842108400000000000000000000000000000000000000000
lemma pkNib3_ok : ∀ t : BitVec 4, packedNibble pkNib3 t =
    (chunk tableSource 3 t, chunk tableDestination 3 t) := by decide +kernel

def packedCut (x : V) : Cut :=
  let a := packedNibble pkNib0 (nibble x 0)
  let b := packedNibble pkNib1 (nibble x 1)
  let c := packedNibble pkNib2 (nibble x 2)
  let d := packedNibble pkNib3 (nibble x 3)
  (a.1 ||| b.1 ||| c.1 ||| d.1) &&& ~~~(a.2 ||| b.2 ||| c.2 ||| d.2)

lemma packedCut_ok (x : V) : packedCut x = cutCode x := by
  simp only [packedCut, pkNib0_ok, pkNib1_ok, pkNib2_ok, pkNib3_ok, cutCode, expand]

def expandedOne (p q : Cut) : Bool :=
  (((p &&& 31) != 0 && (q &&& 70644695826432) != 0) || (((p &&& 992) != 0 && (q &&& 141289391652864) != 0) || (((p &&& 31744) != 0 && (q &&& 282578783305728) != 0) || (((p &&& 0) != 0 && (q &&& 565157601248289) != 0) || (((p &&& 1015808) != 0 && (q &&& 1130315133222912) != 0) || (((p &&& 32505856) != 0 && (q &&& 2260630266445824) != 0) || (((p &&& 273804165120) != 0 && (q &&& 69273666) != 0) || (((p &&& 0) != 0 && (q &&& 0) != 0) || (((p &&& 1040187392) != 0 && (q &&& 4521260532891648) != 0) || (((p &&& 70093866270720) != 0 && (q &&& 138547332) != 0) || (((p &&& 17944029765304320) != 0 && (q &&& 277094664) != 0) || (((p &&& 0) != 0 && (q &&& 0) != 0) || (((p &&& 0) != 0 && (q &&& 9042521619972624) != 0) || (((p &&& 0) != 0 && (q &&& 0) != 0) || (((p &&& 0) != 0 && (q &&& 0) != 0) || (((p &&& 0) != 0 && (q &&& 0) != 0) || false))))))))))))))))

lemma expandedOne_ok (p q : Cut) : oneClash p q = expandedOne p q := by rfl

def packedClash (p q : Cut) : Bool := expandedOne p q || expandedOne q p

lemma packedClash_eq (p : Cut) : packedClash p = clashCheck p := by
  funext q
  simp only [packedClash, clashCheck, expandedOne_ok]

def packedClique : ℕ → List Cut → Bool
  | 0, _ => true
  | 1, ps => !ps.isEmpty
  | n+2, ps => (n+2 ≤ ps.length) && (suffixes ps).any (fun (p,r) =>
      packedClique (n+1) (r.filter (packedClash p)))

lemma packedClique_ok : ∀ n ps, packedClique n ps = hasClique n ps
  | 0, _ => rfl
  | 1, [] => rfl
  | 1, p :: ps => by simp [packedClique, hasClique, suffixes]
  | n+2, ps => by
    simp only [packedClique, hasClique]
    congr 1
    apply congrArg (fun f => (suffixes ps).any f)
    funext t
    obtain ⟨p,r⟩ := t
    rw [packedClash_eq, packedClique_ok (n+1)]
    rfl

lemma any_mixed (cs : List Cut) :
    cs.any mixedCheck = !(cs.filter mixedCheck).isEmpty := by
  induction cs with
  | nil => rfl
  | cons c cs ih => cases h : mixedCheck c <;> simp [h, ih]

def packedFew (n : ℕ) (cs : List Cut) : Bool :=
  let l := cs.length
  if n+2 < l then true else
  let privateCuts := cachePrivate 0 (cacheTails cs).2
  if n+2 = l then privateCuts.any mixedCheck else
    packedClique (n+2-l+1) (privateCuts.filter mixedCheck)

lemma packedFew_eq (n : ℕ) (cs : List Cut) : packedFew n cs = cachedFew n cs := by
  simp only [packedFew, cachedFew]
  split
  · rename_i h
    simp [h]
  · rename_i h
    simp only [h, decide_false, Bool.false_or]
    split
    · rename_i heq
      simp only [heq, Nat.sub_self, Nat.zero_add, ← packedClique_ok, packedClique, any_mixed]
    · rw [packedClique_ok]

def packedTag (x : V) : Tagged := (x,packedCut x)

lemma packedTag_eq : packedTag = tag := by
  funext x
  simp only [packedTag, tag, packedCut_ok]

def packedReject (n : ℕ) (xs : List Tagged) : Bool :=
  packedFew n (xs.map Prod.snd) ||
    match n with
    | 0 => !terminal (xs.map Prod.fst)
    | 1 => !(terminal (xs.map Prod.fst) || leafGate (xs.map Prod.fst))
    | k+2 => compactHit (k+2) (xs.map Prod.fst)

lemma packedReject_eq (n : ℕ) (xs : List Tagged) :
    packedReject n xs = taggedReject false n xs := by
  rcases n with _ | (_ | k) <;>
    simp only [packedReject, taggedReject, packedFew_eq, Bool.false_eq_true, ↓reduceIte]

def packedRow (n i : ℕ) : Bool :=
  let xs := stateAt n i
  decide xs.Nodup &&
    match n with
    | 0 => !terminal xs
    | 1 => !(terminal xs || leafGate xs)
    | k+2 => !terminal xs &&
      (taggedBranchesUsing packedTag (k+1) (xs.map packedTag)).all (packedReject (k+1))

lemma packedRow_eq (n i : ℕ) : packedRow n i = certRow n i := by
  rw [← cachedRow_eq false]
  rcases n with _ | (_ | k) <;> simp only [packedRow, cachedRow, packedTag_eq,
    taggedBranches, funext (packedReject_eq _)]

def packedBlock (n start count : ℕ) : Bool := (List.range count).all (fun j => packedRow n (start+j))

lemma packedChunk {n start count : ℕ} (h : packedBlock n start count = true) :
    RowsChecked n start (start+count) := by
  apply checkedChunk
  simpa only [certBlock, packedBlock, packedRow_eq] using h

end PEqualNP.Outside.L_clb_146.Residual

namespace PEqualNP.Outside.L_clb_146.Residual

abbrev Coverage := Cut × Cut

def coverAdd (c : Cut) (v : Coverage) : Coverage := (c ||| v.1, (c &&& v.1) ||| v.2)

def coverCount : List Cut → Coverage
  | [] => (0,0)
  | c :: cs => coverAdd c (coverCount cs)

lemma cover_union (cs : List Cut) : (coverCount cs).1 = cutUnion cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [coverCount, coverAdd, cutUnion, ih]

lemma cover_twice (cs : List Cut) (i : Fin 54) :
    (coverCount cs).2[i.val] = true → (coverCount cs).1[i.val] = true := by
  induction cs with
  | nil => simp [coverCount]
  | cons c cs ih =>
    simp only [coverCount, coverAdd, BitVec.getElem_or, BitVec.getElem_and, Bool.or_eq_true,
      Bool.and_eq_true]
    tauto

lemma cover_swap (x y : Cut) (v : Coverage) : coverAdd y (coverAdd x v) = coverAdd x (coverAdd y v) := by
  apply Prod.ext <;> apply BitVec.eq_of_getElem_eq <;> intro i hi <;>
    simp only [coverAdd, BitVec.getElem_or, BitVec.getElem_and] <;>
    cases x[i] <;> cases y[i] <;> simp

lemma cover_perm {xs ys : List Cut} (h : xs.Perm ys) : coverCount xs = coverCount ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [coverCount, ih]
  | swap x y cs => exact cover_swap x y (coverCount cs)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

lemma cover_single (c : Cut) (cs : List Cut) :
    c &&& ~~~(coverCount (c::cs)).2 = c &&& ~~~(cutUnion cs) := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have h := cover_twice cs ⟨i,hi⟩
  simp only [coverCount, coverAdd, ← cover_union, BitVec.getElem_and, BitVec.getElem_or,
    BitVec.getElem_not]
  cases ec : c[i] <;> cases eu : (coverCount cs).1[i] <;>
    cases ed : (coverCount cs).2[i] <;> simp_all

lemma singles_first {α : Type} (cs : List α) : (singles cs).map Prod.fst = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [singles, List.map_cons, List.map_map]
    exact congrArg (c :: ·) ih

lemma cover_private (xs : List V) :
    (xs.map cutCode).map (fun c => c &&& ~~~(coverCount (xs.map cutCode)).2) =
    cachePrivate 0 (cacheTails (xs.map cutCode)).2 := by
  rw [cachePrivate_spec]
  conv_lhs => arg 2; arg 2; rw [← singles_first xs]
  simp only [List.map_map, Function.comp_def]
  apply List.map_congr_left
  rintro ⟨x,r⟩ h
  have hz : (0 : Cut) ||| cuts r = cuts r := BitVec.zero_or
  rw [hz]
  rw [cover_perm ((single_perm h).map cutCode)]
  exact (cover_single (cutCode x) (r.map cutCode)).trans (by rw [cutUnion_map])

def sharedFew (n : ℕ) (cs : List Cut) (dup : Cut) : Bool :=
  let l := cs.length
  if n+2 < l then true else
  if n+2 = l then cs.any (fun c => mixedCheck (c &&& ~~~dup)) else
    packedClique (n+2-l+1) ((cs.map (fun c => c &&& ~~~dup)).filter mixedCheck)

lemma sharedFew_eq (n : ℕ) (xs : List V) :
    sharedFew n (xs.map cutCode) (coverCount (xs.map cutCode)).2 = packedFew n (xs.map cutCode) := by
  simp only [sharedFew, packedFew]
  split
  · rfl
  · split
    · rw [← cover_private]
      simp only [List.any_map, Function.comp_def]
    · rw [cover_private]

def withCover (xs : List Tagged) : List Tagged × Coverage := (xs,coverCount (xs.map Prod.snd))

def sharedBranches (n : ℕ) (xs : List Tagged) : List (List Tagged × Coverage) :=
  (pairs xs).flatMap fun (x,y,r) =>
    let d := coverCount (r.map Prod.snd)
    [x.1 &&& y.1, x.1 ||| y.1].flatMap fun z =>
      if z == 0 || z == BitVec.allOnes 16 || xs.any (fun w => z == w.1) then [] else
      let wz := packedTag z
      let c := d.1 ||| wz.2
      let t := wz :: r
      let ok := fun (l : ℕ) (mask : Cut) => l ≤ n+2 && mask == BitVec.allOnes 54
      (if ok t.length c then [(t,coverAdd wz.2 d)] else []) ++
      (if ok (t.length+1) (c ||| x.2) then [(wz :: x :: r, coverAdd wz.2 (coverAdd x.2 d))] else []) ++
      (if ok (t.length+1) (c ||| y.2) then [(wz :: y :: r, coverAdd wz.2 (coverAdd y.2 d))] else []) ++
      (if ok (t.length+2) (c ||| x.2 ||| y.2) then
        [(wz :: x :: y :: r, coverAdd wz.2 (coverAdd x.2 (coverAdd y.2 d)))] else [])

lemma sharedBranches_eq (n : ℕ) (xs : List Tagged) :
    sharedBranches n xs = (taggedBranchesUsing packedTag n xs).map withCover := by
  simp only [sharedBranches, taggedBranchesUsing, List.map_flatMap]
  apply congrArg (fun f => (pairs xs).flatMap f)
  funext t
  obtain ⟨x,y,r⟩ := t
  apply congrArg (fun f => [x.1 &&& y.1, x.1 ||| y.1].flatMap f)
  funext z
  split
  · rfl
  · simp only [List.map_append, cover_union]
    split <;> split <;> split <;> split <;> rfl

def sharedReject (n : ℕ) (p : List Tagged × Coverage) : Bool :=
  sharedFew n (p.1.map Prod.snd) p.2.2 ||
    match n with
    | 0 => !terminal (p.1.map Prod.fst)
    | 1 => !(terminal (p.1.map Prod.fst) || leafGate (p.1.map Prod.fst))
    | k+2 => compactHit (k+2) (p.1.map Prod.fst)

lemma sharedReject_eq (n : ℕ) (xs : List V) :
    sharedReject n (withCover (xs.map tag)) = taggedReject false n (xs.map tag) := by
  rw [← packedReject_eq]
  rcases n with _ | (_ | k) <;> simp only [sharedReject, withCover, packedReject, tagSnd, sharedFew_eq]

def sharedRow (n i : ℕ) : Bool :=
  let xs := stateAt n i
  decide xs.Nodup &&
    match n with
    | 0 => !terminal xs
    | 1 => !(terminal xs || leafGate xs)
    | k+2 => !terminal xs && (sharedBranches (k+1) (xs.map packedTag)).all (sharedReject (k+1))

lemma sharedRow_eq (n i : ℕ) : sharedRow n i = certRow n i := by
  rcases n with _ | (_ | k)
  · rfl
  · rfl
  · simp only [sharedRow, certRow, sharedBranches_eq, packedTag_eq]
    have eq (l : List V) : taggedBranchesUsing tag (k+1) (l.map tag) =
        (branches (k+1) l).map (List.map tag) := taggedBranches_spec _ _
    simp only [eq, List.all_map, Function.comp_def, sharedReject_eq, taggedReject_spec]

def sharedBlock (n start count : ℕ) : Bool := (List.range count).all (fun j => sharedRow n (start+j))

lemma sharedChunk {n start count : ℕ} (h : sharedBlock n start count = true) :
    RowsChecked n start (start+count) := by
  apply checkedChunk
  simpa only [certBlock, sharedBlock, sharedRow_eq] using h

end PEqualNP.Outside.L_clb_146.Residual

-- Gate semantics and compression adapt PEqualNP.Outside.L_clb_162 and L_clb_160
-- at ddc2c5d9926dcd1454db39685d7294202a38246b.
namespace PEqualNP.Outside.L_clb_146.Muted

open Finset PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
abbrev Signal := BitVec 18
abbrev V := Signal
def core : List V := [65551,240,3840,61440,135441,8738,17476,34952]
abbrev src := core
def base : Finset V := core.toFinset
def a : V := 311
def b : V := 65224
abbrev posWord := a
abbrev negWord := b
def mix (op : Bool) (a b : Signal) := if op then a ||| b else a &&& b
def useful (a : Signal) : Prop := a ≠ 0 ∧ a ≠ BitVec.allOnes 18
theorem onesRA (a : Signal) : a &&& 262143 = a := BitVec.and_allOnes
theorem onesLA (a : Signal) : 262143 &&& a = a := BitVec.allOnes_and
theorem onesRO (a : Signal) : a ||| 262143 = 262143 := BitVec.or_allOnes
theorem onesLO (a : Signal) : 262143 ||| a = 262143 := BitVec.allOnes_or


def gateWord (g : Gate) (w : List Signal) : Signal :=
  let vals := g.inputs.map (fun i => w.getD i 0)
  match vals with
  | [] => match g.op with | .and => BitVec.allOnes 18 | _ => 0
  | [a] => a
  | a::b::_ => mix (match g.op with | .or => true | _ => false) a b
def advance (w : List Signal) (g : Gate) := w ++ [gateWord g w]
def gated (g : Gate) := (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2
theorem lookupMem (w : List Signal) (i : Nat) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ w := by
  by_cases hi : i < w.length
  · right; rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem ..
  · left; exact List.getD_eq_default _ _ (by omega)

theorem newGate (w : List Signal) (g : Gate) (hg : gated g) (nz : useful (gateWord g w))
    (fresh : gateWord g w ∉ w) :
    ∃ op a b, a ∈ w ∧ b ∈ w ∧ useful a ∧ useful b ∧
      gateWord g w = mix op a b ∧ gateWord g w ≠ a ∧ gateWord g w ≠ b := by
  rcases g with ⟨kind,args⟩
  obtain ⟨op,len⟩ := hg
  change args.length ≤ 2 at len
  change kind = .and ∨ kind = .or at op
  cases args with
  | nil =>
    rcases op with rfl | rfl <;> simp [gateWord,useful] at nz
  | cons i rest =>
    cases rest with
    | nil =>
      have h := lookupMem w i
      change useful (w.getD i 0) at nz
      change w.getD i 0 ∉ w at fresh
      exact (nz.1 (h.resolve_right fresh)).elim
    | cons j rest =>
      have rem : rest = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at len; omega)
      subst rest
      let a := w.getD i 0; let b := w.getD j 0
      let tag := match kind with | .or => true | _ => false
      have value : gateWord ⟨kind,[i,j]⟩ w = mix tag a b := rfl
      have ma : a ∈ w := by
        rcases lookupMem w i with h | h
        · change a = 0 at h
          rcases op with rfl | rfl <;> simp [mix,tag,h] at value <;> rw [value] at nz fresh
          · exact (nz.1 rfl).elim
          · rcases lookupMem w j with e | e
            · exact (nz.1 e).elim
            · exact (fresh e).elim
        · exact h
      have mb : b ∈ w := by
        rcases lookupMem w j with h | h
        · change b = 0 at h
          rcases op with rfl | rfl <;> simp [mix,tag,h] at value <;> rw [value] at nz fresh
          · exact (nz.1 rfl).elim
          · exact (fresh ma).elim
        · exact h
      have neA : gateWord ⟨kind,[i,j]⟩ w ≠ a := fun eq => fresh (eq ▸ ma)
      have neB : gateWord ⟨kind,[i,j]⟩ w ≠ b := fun eq => fresh (eq ▸ mb)
      have ua : useful a := by
        constructor
        · intro e
          rw [e] at value
          rcases op with rfl | rfl
          · exact nz.1 (value.trans BitVec.zero_and)
          · exact neB (value.trans BitVec.zero_or)
        · intro e
          rw [e] at value
          rcases op with rfl | rfl
          · exact neB (value.trans BitVec.allOnes_and)
          · exact nz.2 (value.trans BitVec.allOnes_or)
      have ub : useful b := by
        constructor
        · intro e
          rw [e] at value
          rcases op with rfl | rfl
          · exact nz.1 (value.trans BitVec.and_zero)
          · exact neA (value.trans BitVec.or_zero)
        · intro e
          rw [e] at value
          rcases op with rfl | rfl
          · exact neA (value.trans BitVec.and_allOnes)
          · exact nz.2 (value.trans BitVec.or_allOnes)
      exact ⟨tag,a,b,ma,mb,ua,ub,value,neA,neB⟩


def atRow (i : Fin 18) (w : Signal) := w.getLsbD i.val
theorem srcRows : ∀ u v : Fin 4, src.map (atRow ⟨4*u.val+v.val,by omega⟩) = oneEach u v := by decide
theorem mapGet (ws : List Signal) (j : Nat) (i : Fin 18) :
    (ws.map (atRow i)).getD j false = atRow i (ws.getD j 0) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases ws[j]? <;> simp [atRow]
theorem advanceRow (w : List Signal) (i : Fin 18) (g : Gate) (hg : gated g) :
    atRow i (gateWord g w) =
      g.op.eval (g.inputs.map fun j => (w.map (atRow i)).getD j false) := by
  obtain ⟨op,len⟩ := hg
  rcases g with ⟨op',args⟩
  change op' = .and ∨ op' = .or at op
  change args.length ≤ 2 at len
  have ones : ∀ r : Fin 18, atRow r (BitVec.allOnes 18) = true := by decide
  have z : atRow i 0 = false := by simp [atRow]
  have aa (a b : Signal) : atRow i (a &&& b) = (atRow i a && atRow i b) := BitVec.getLsbD_and
  have oo (a b : Signal) : atRow i (a ||| b) = (atRow i a || atRow i b) := BitVec.getLsbD_or
  cases args with
  | nil => rcases op with rfl | rfl
           · exact ones i
           · exact z
  | cons a rest =>
    cases rest with
    | nil => rcases op with rfl | rfl <;> simp only [List.map_cons,List.map_nil,mapGet] <;> simp [gateWord,GateOp.eval]
    | cons b rest =>
      have e : rest = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at len; omega)
      subst rest
      rcases op with rfl | rfl <;> simp only [List.map_cons,List.map_nil,mapGet] <;> simp [gateWord,GateOp.eval,mix,aa,oo]

def evalStep (w : List Bool) (g : Gate) := w ++ [g.op.eval (g.inputs.map (fun j => w.getD j false))]
theorem foldRow (gs : List Gate) (w : List Signal) (i : Fin 18) (h : ∀ g ∈ gs, gated g) :
    (gs.foldl advance w).map (atRow i) = gs.foldl evalStep (w.map (atRow i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons,List.foldl_cons,ih _ (fun a ha => h _ (List.mem_cons_of_mem _ ha))]
    simp [advance,evalStep,advanceRow w i g (h _ (by simp))]
theorem monoGated (C : Circuit) (h : Monotone2 C) : ∀ g ∈ C.gates, gated g := by
  intro g hg; obtain ⟨op,len⟩ := h _ hg
  exact ⟨by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using op,len⟩
theorem evalWord (C : Circuit) (mono : Monotone2 C) (u v : Fin 4) :
    atRow ⟨4*u.val+v.val,by omega⟩ ((C.gates.foldl advance src).getD C.output 0) =
    C.eval (oneEach u v) := by
  rw [← mapGet,foldRow _ _ _ (monoGated _ mono),srcRows]
  rfl
theorem posTable : ∀ u v : Fin 4, atRow ⟨4*u.val+v.val,by omega⟩ posWord = (311 : Nat).testBit (4*u.val+v.val) := by decide
theorem negTable : ∀ u v : Fin 4, atRow ⟨4*u.val+v.val,by omega⟩ negWord = !(311 : Nat).testBit (4*u.val+v.val) := by decide


def operation (x y z : V) : Prop := z = x &&& y ∨ z = x ||| y

def Made : ℕ → Finset V → Prop
  | 0, av => av = base
  | n+1, av => ∃ t x y z, Made n t ∧ x ∈ t ∧ y ∈ t ∧ operation x y z ∧ av = insert z t


lemma tape_program (gs : List Gate) (mono : ∀ g ∈ gs, gated g)
    (w : List Signal) (n : ℕ) (av : Finset V) (made : Made n av)
    (covers : ∀ x ∈ w, useful x → x ∈ av) :
    ∃ m t, m ≤ n + gs.length ∧ Made m t ∧
      ∀ x ∈ gs.foldl advance w, useful x → x ∈ t := by
  induction gs generalizing w n av with
  | nil => exact ⟨n, av, by simp, made, covers⟩
  | cons g gs ih =>
    have legal := mono g (by simp)
    let z := gateWord g w
    have tail := fun x hx => mono x (List.mem_cons_of_mem g hx)
    by_cases fresh : useful z ∧ z ∉ w
    · obtain ⟨op,x,y,hx,hy,ux,uy,value,_,_⟩ := newGate w g legal fresh.1 fresh.2
      have mixop : operation x y z := by
        change operation x y (gateWord g w)
        rw [value]
        cases op <;> simp [operation,mix]
      have nz : Made (n+1) (insert z av) :=
        ⟨av,x,y,z,made,covers x hx ux,covers y hy uy,mixop,rfl⟩
      have cover' (q) (hq : q ∈ advance w g) (uq : useful q) : q ∈ insert z av := by
        rcases (show q ∈ w ∨ q=z by simpa [advance,z] using hq) with old | rfl
        · exact Finset.mem_insert_of_mem (covers q old uq)
        · exact Finset.mem_insert_self ..
      obtain ⟨m,t,hm,made',covered⟩ := ih tail _ _ _ nz cover'
      exact ⟨m,t,by simp only [List.length_cons]; omega,made',covered⟩
    · have cover' (q) (hq : q ∈ advance w g) (uq : useful q) : q ∈ av := by
        rcases (show q ∈ w ∨ q=z by simpa [advance,z] using hq) with old | eq
        · exact covers q old uq
        · rw [eq] at uq ⊢
          have old : z ∈ w := by
            by_contra h
            exact fresh ⟨uq,h⟩
          exact covers z old uq
      obtain ⟨m,t,hm,made',covered⟩ := ih tail _ _ _ made cover'
      exact ⟨m,t,by simp only [List.length_cons]; omega,made',covered⟩

def goals : Finset V := {a, b}

def Live : ℕ → Finset V → Prop
  | 0, s => s = goals
  | k+1, s => Live k s ∨ ∃ x y z r, x ≠ y ∧ operation x y z ∧ z ∉ s ∧
      s = insert x (insert y r) ∧ Live k (insert z r)

lemma live_pad {k l : ℕ} {s : Finset V} (h : Live k s) (hle : k ≤ l) : Live l s := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

lemma live_first {k : ℕ} {s : Finset V} (h : Live (k+1) s) :
    s = goals ∨ ∃ x y z r, x ≠ y ∧ operation x y z ∧ z ∉ s ∧
      s = insert x (insert y r) ∧ Live k (insert z r) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with h | h
    · rcases ih h with h | ⟨x, y, z, r, hxy, hop, hz, hs, hl⟩
      · exact .inl h
      · exact .inr ⟨x, y, z, r, hxy, hop, hz, hs, .inl hl⟩
    · exact .inr h

lemma live_card {k : ℕ} {s : Finset V} (h : Live k s) : s.card ≤ k+2 := by
  induction k generalizing s with
  | zero =>
    change s = goals at h
    subst s
    decide
  | succ k ih =>
    rcases h with h | ⟨x, y, z, r, _, _, hz, rfl, h⟩
    · have := ih h
      omega
    · have hzr : z ∉ r := fun hz' => hz (by simp [hz'])
      have h' := ih h
      rw [Finset.card_insert_of_notMem hzr] at h'
      have h₁ := Finset.card_insert_le x (insert y r)
      have h₂ := Finset.card_insert_le y r
      omega

lemma compress {n k : ℕ} {av t : Finset V} (hm : Made n av) (ht : t ⊆ av) (hl : Live k t) :
    ∃ s ⊆ base, Live (n+k) s := by
  induction n generalizing k av t with
  | zero =>
    change av = base at hm
    exact ⟨t, hm ▸ ht, by simpa using hl⟩
  | succ n ih =>
    obtain ⟨p, x, y, z, hp, hx, hy, hop, rfl⟩ := hm
    by_cases hsub : t ⊆ p
    · obtain ⟨s, hs, h⟩ := ih hp hsub hl
      exact ⟨s, hs, live_pad h (by omega)⟩
    have hz : z ∈ t := by
      by_contra hz
      exact hsub (fun u hu => (Finset.mem_insert.mp (ht hu)).resolve_left (fun e => hz (e ▸ hu)))
    have hzp : z ∉ p := fun h => hsub (by simpa [Finset.insert_eq_of_mem h] using ht)
    have hxy : x ≠ y := by
      rintro rfl
      rcases hop with h | h <;> exact hzp (by simpa [h] using hx)
    let r := t.erase z
    have hr : r ⊆ p := fun u hu =>
      (Finset.mem_insert.mp (ht (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
    have hu : insert x (insert y r) ⊆ p := Finset.insert_subset hx (Finset.insert_subset hy hr)
    have htail : Live k (insert z r) := by simpa [r, Finset.insert_erase hz] using hl
    have hstep : Live (k+1) (insert x (insert y r)) :=
      .inr ⟨x, y, z, r, hxy, hop, fun h => hzp (hu h), rfl, htail⟩
    obtain ⟨s, hs, h⟩ := ih hp hu hstep
    exact ⟨s, hs, by rwa [show n+1+k = n+(k+1) by omega]⟩

def Separates (u v : Fin 18) (x : V) : Prop :=
  x.getLsbD u.val = true ∧ x.getLsbD v.val = false

lemma op_separates {u v : Fin 18} {x y z : V} (ho : operation x y z) (h : Separates u v z) :
    Separates u v x ∨ Separates u v y := by
  rcases ho with rfl | rfl <;> revert h <;>
    simp only [Separates, BitVec.getLsbD_and, BitVec.getLsbD_or] <;>
    cases x.getLsbD u.val <;> cases x.getLsbD v.val <;>
    cases y.getLsbD u.val <;> cases y.getLsbD v.val <;> simp

lemma live_separates {k : ℕ} {s : Finset V} (u v : Fin 18)
    (g : Separates u v a ∨ Separates u v b) (h : Live k s) : ∃ z ∈ s, Separates u v z := by
  induction k generalizing s with
  | zero =>
    change s = goals at h
    subst s
    rcases g with h | h
    · exact ⟨a, by simp [goals], h⟩
    · exact ⟨b, by simp [goals], h⟩
  | succ k ih =>
    rcases h with h | ⟨x, y, z, r, _, ho, _, rfl, h⟩
    · exact ih h
    · obtain ⟨q, hq, hsep⟩ := ih h
      rcases Finset.mem_insert.mp hq with rfl | hq
      · rcases op_separates ho hsep with hx | hy
        · exact ⟨x, by simp, hx⟩
        · exact ⟨y, by simp, hy⟩
      · exact ⟨q, by simp [hq], hsep⟩


lemma forced_input (x : V) (hx : x ∈ base) :
    ∃ u v, (Separates u v a ∨ Separates u v b) ∧
      ∀ z ∈ base, Separates u v z → z = x := by
  have aux (u v : Fin 18) (x : V)
      (h : ∀ i : Fin 8, Separates u v (core.getD i.val 0) → core.getD i.val 0 = x) :
      ∀ z ∈ base, Separates u v z → z = x := by
    intro z hz hs
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hz)
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      using h ⟨i, hi⟩ (by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using hs)
  simp only [base, core, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, 12, by unfold Separates; decide, aux 0 12 _ (by unfold Separates; decide)⟩
  · exact ⟨4, 12, by unfold Separates; decide, aux 4 12 _ (by unfold Separates; decide)⟩
  · exact ⟨8, 12, by unfold Separates; decide, aux 8 12 _ (by unfold Separates; decide)⟩
  · exact ⟨12, 0, by unfold Separates; decide, aux 12 0 _ (by unfold Separates; decide)⟩
  · exact ⟨0, 3, by unfold Separates; decide, aux 0 3 _ (by unfold Separates; decide)⟩
  · exact ⟨1, 3, by unfold Separates; decide, aux 1 3 _ (by unfold Separates; decide)⟩
  · exact ⟨2, 3, by unfold Separates; decide, aux 2 3 _ (by unfold Separates; decide)⟩
  · exact ⟨3, 0, by unfold Separates; decide, aux 3 0 _ (by unfold Separates; decide)⟩

lemma live_from_core {k : ℕ} {s : Finset V} (hs : s ⊆ base) (h : Live k s) : Live k base := by
  suffices s = base by rwa [this] at h
  apply Finset.Subset.antisymm hs
  intro x hx
  obtain ⟨u, v, g, hu⟩ := forced_input x hx
  obtain ⟨z, hz, hv⟩ := live_separates u v g h
  exact (hu z (hs hz) hv) ▸ hz



end PEqualNP.Outside.L_clb_146.Muted

namespace PEqualNP.Outside.L_clb_146.Muted

def bitOp {m : ℕ} (x y z : BitVec m) : Prop := z = x &&& y ∨ z = x ||| y

def projectedLive {m : ℕ} (A B : BitVec m) : ℕ → Finset (BitVec m) → Prop
  | 0, s => s = {A,B}
  | k+1, s => projectedLive A B k s ∨ ∃ x y z r, x ≠ y ∧ bitOp x y z ∧ z ∉ s ∧
      s = insert x (insert y r) ∧ projectedLive A B k (insert z r)

def producible {m : ℕ} (A B : BitVec m) : ℕ → Finset (BitVec m) → Prop
  | 0, s => A ∈ s ∧ B ∈ s
  | k+1, s => producible A B k s ∨ ∃ x ∈ s, ∃ y ∈ s, ∃ z,
      bitOp x y z ∧ producible A B k (insert z s)

lemma producible_grow {m k : ℕ} {A B : BitVec m} {s t : Finset (BitVec m)}
    (h : producible A B k s) (sub : s ⊆ t) : producible A B k t := by
  induction k generalizing s t with
  | zero => exact ⟨sub h.1,sub h.2⟩
  | succ k ih =>
    rcases h with h | ⟨x,hx,y,hy,z,op,h⟩
    · exact .inl (ih h sub)
    · exact .inr ⟨x,sub hx,y,sub hy,z,op,ih h (Finset.insert_subset_insert z sub)⟩

lemma projected_pad {m k n : ℕ} {A B : BitVec m} {s : Finset (BitVec m)}
    (h : projectedLive A B k s) (hn : k ≤ n) : projectedLive A B n s := by
  induction hn with
  | refl => exact h
  | step _ ih => exact .inl ih

lemma extract_projected {m k : ℕ} {A B : BitVec m} {s : Finset (BitVec m)}
    (h : producible A B k s) : ∃ t ⊆ s, projectedLive A B k t := by
  induction k generalizing s with
  | zero =>
    exact ⟨{A,B},Finset.insert_subset h.1 (Finset.singleton_subset_iff.mpr h.2),rfl⟩
  | succ k ih =>
    rcases h with h | ⟨x,hx,y,hy,z,op,h⟩
    · obtain ⟨t,sub,h⟩ := ih h
      exact ⟨t,sub,.inl h⟩
    obtain ⟨t,sub,h⟩ := ih h
    by_cases within : t ⊆ s
    · exact ⟨t,within,.inl h⟩
    have fresh : z ∉ s := fun hz => within (by simpa [Finset.insert_eq_of_mem hz] using sub)
    have need : z ∈ t := by
      by_contra hn
      exact within fun u hu => (Finset.mem_insert.mp (sub hu)).resolve_left fun eq => hn (eq ▸ hu)
    let r := t.erase z
    have hr : r ⊆ s := fun u hu =>
      (Finset.mem_insert.mp (sub (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
    have pre : insert x (insert y r) ⊆ s := Finset.insert_subset hx (Finset.insert_subset hy hr)
    have diff : x ≠ y := by
      rintro rfl
      rcases op with eq | eq <;> exact fresh (by simpa [eq] using hx)
    exact ⟨_,pre,.inr ⟨x,y,z,r,diff,op,fun hz => fresh (pre hz),rfl, by
      simpa [r,Finset.insert_erase need] using h⟩⟩

def isConst {m : ℕ} (w : BitVec m) : Bool := w == 0 || w == BitVec.allOnes m

def constCount {m : ℕ} (project : V → BitVec m) (s : Finset V) : ℕ :=
  (s.filter (fun w => isConst (project w) = true)).card

def generators {m : ℕ} (project : V → BitVec m) (s : Finset V) : Finset (BitVec m) :=
  (s.image project).filter (fun w => isConst w = false)

lemma const_shape {m : ℕ} {x : BitVec m} : isConst x = true ↔ x = 0 ∨ x = BitVec.allOnes m := by
  simp [isConst]

lemma const_insert_le {m : ℕ} (p : V → BitVec m) (s : Finset V) (x : V) :
    constCount p (insert x s) ≤ constCount p s + 1 := by
  unfold constCount
  rw [Finset.filter_insert]
  split
  · exact Finset.card_insert_le ..
  · omega

lemma const_insert_false {m : ℕ} (p : V → BitVec m) (s : Finset V) (x : V)
    (non : isConst (p x) = false) : constCount p (insert x s) = constCount p s := by
  simp [constCount,Finset.filter_insert,non]

lemma const_insert_true {m : ℕ} (p : V → BitVec m) (s : Finset V) (x : V)
    (fresh : x ∉ s) (yes : isConst (p x) = true) :
    constCount p (insert x s) = constCount p s + 1 := by
  simp [constCount,Finset.filter_insert,yes,Finset.card_insert_of_notMem, fresh]

lemma const_insert_ge {m : ℕ} (p : V → BitVec m) (s : Finset V) (x : V) :
    constCount p s ≤ constCount p (insert x s) := by
  apply Finset.card_le_card
  exact Finset.filter_subset_filter _ (Finset.subset_insert ..)

lemma generator_mem {m : ℕ} (p : V → BitVec m) {s : Finset V} {x : V}
    (hx : x ∈ s) (non : isConst (p x) = false) : p x ∈ generators p s :=
  Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x,hx,rfl⟩,non⟩

lemma constant_op {m : ℕ} {x y z : BitVec m} (op : bitOp x y z)
    (someConst : isConst x = true ∨ isConst y = true) :
    isConst z = true ∨ z = x ∨ z = y := by
  rcases someConst with h | h <;> rcases const_shape.mp h with eq | eq <;>
    rcases op with rfl | rfl <;> simp [eq,isConst]

lemma consts_closed {m : ℕ} {x y z : BitVec m} (op : bitOp x y z)
    (cx : isConst x = true) (cy : isConst y = true) : isConst z = true := by
  rcases constant_op op (.inl cx) with h | rfl | rfl
  · exact h
  · exact cx
  · exact cy

lemma project_budget {m n : ℕ} {s : Finset V} (p : V → BitVec m)
    (preserve : ∀ {x y z}, operation x y z → bitOp (p x) (p y) (p z))
    (ha : isConst (p a) = false) (hb : isConst (p b) = false) (live : Live n s) :
    ∃ k, k + constCount p s ≤ n ∧ producible (p a) (p b) k (generators p s) := by
  induction n generalizing s with
  | zero =>
    change s = goals at live
    subst s
    refine ⟨0,by simp [goals,constCount,Finset.filter_insert,ha,hb],?_,?_⟩
    · exact generator_mem p (by simp [goals]) ha
    · exact generator_mem p (by simp [goals]) hb
  | succ n ih =>
    rcases live with h | ⟨x,y,z,r,_,op,fresh,rfl,h⟩
    · obtain ⟨k,c,h⟩ := ih h
      exact ⟨k,by omega,h⟩
    obtain ⟨k,c,h⟩ := ih h
    have hop := preserve op
    let src := insert x (insert y r)
    have hx : x ∈ src := by simp [src]
    have hy : y ∈ src := by simp [src]
    have hr : r ⊆ src := by intro u hu; simp [src,hu]
    have zfresh : z ∉ r := fun hz => fresh (hr hz)
    have next : generators p (insert z r) ⊆ insert (p z) (generators p src) := by
      intro u hu
      obtain ⟨mem,non⟩ := Finset.mem_filter.mp hu
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp mem
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact Finset.mem_insert_self ..
      · exact Finset.mem_insert_of_mem (generator_mem p (hr hv) non)
    have baseLe := const_insert_ge p r z
    by_cases cx : isConst (p x) = true <;> by_cases cy : isConst (p y) = true
    all_goals try
      have constant : isConst (p x) = true ∨ isConst (p y) = true := by tauto
      have sub : generators p (insert z r) ⊆ generators p src := by
        intro u hu
        rcases Finset.mem_insert.mp (next hu) with rfl | mem
        · have non := (Finset.mem_filter.mp hu).2
          rcases constant_op hop constant with cz | ez | ez
          · simp_all
          · rw [ez] at non ⊢
            exact generator_mem p hx non
          · rw [ez] at non ⊢
            exact generator_mem p hy non
        · exact mem
      refine ⟨k,?_,producible_grow h sub⟩
    · have zconst := consts_closed hop cx cy
      have eq := const_insert_true p r z zfresh zconst
      have h1 := const_insert_le p (insert y r) x
      have h2 := const_insert_le p r y
      omega
    · have eq := const_insert_false p r y (Bool.eq_false_iff.mpr cy)
      have h1 := const_insert_le p (insert y r) x
      omega
    · have eq := const_insert_false p (insert y r) x (Bool.eq_false_iff.mpr cx)
      have h1 := const_insert_le p r y
      omega
    · have xx := Bool.eq_false_iff.mpr cx
      have yy := Bool.eq_false_iff.mpr cy
      have e1 := const_insert_false p (insert y r) x xx
      have e2 := const_insert_false p r y yy
      refine ⟨k+1,by omega,.inr ⟨p x,generator_mem p hx xx,p y,generator_mem p hy yy,
        p z,hop,producible_grow h next⟩⟩

theorem projected_necessary {m n : ℕ} {s : Finset V} (p : V → BitVec m)
    (preserve : ∀ {x y z}, operation x y z → bitOp (p x) (p y) (p z))
    (ha : isConst (p a) = false) (hb : isConst (p b) = false) (live : Live n s) :
    constCount p s ≤ n ∧ ∃ t ⊆ generators p s,
      projectedLive (p a) (p b) (n - constCount p s) t := by
  obtain ⟨k,c,h⟩ := project_budget p preserve ha hb live
  obtain ⟨t,sub,small⟩ := extract_projected h
  exact ⟨by omega,t,sub,projected_pad small (by omega)⟩

end PEqualNP.Outside.L_clb_146.Muted

namespace PEqualNP.Outside.L_clb_146.Muted

open Finset PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def MonoAt (i j : ℕ) (w : V) : Prop := w.getLsbD i = true → w.getLsbD j = true

def Orders (w : V) : Prop := MonoAt 16 0 w ∧ MonoAt 16 3 w ∧ MonoAt 17 0 w ∧ MonoAt 17 12 w

lemma monoAt_gate {i j : ℕ} {x y z : V} (op : operation x y z)
    (hx : MonoAt i j x) (hy : MonoAt i j y) : MonoAt i j z := by
  rcases op with rfl | rfl <;>
    simp only [MonoAt,BitVec.getLsbD_and,BitVec.getLsbD_or,Bool.and_eq_true,Bool.or_eq_true] at * <;> tauto

lemma made_orders {k : ℕ} {s : Finset V} (h : Made k s) : ∀ w ∈ s, Orders w := by
  induction k generalizing s with
  | zero =>
    intro w hw
    change s = base at h
    subst s
    simp only [base,core,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold Orders MonoAt <;> decide
  | succ k ih =>
    obtain ⟨s,x,y,z,hm,hx,hy,op,rfl⟩ := h
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | old
    · obtain ⟨x1,x2,x3,x4⟩ := ih hm _ hx
      obtain ⟨y1,y2,y3,y4⟩ := ih hm _ hy
      exact ⟨monoAt_gate op x1 y1,monoAt_gate op x2 y2,monoAt_gate op x3 y3,monoAt_gate op x4 y4⟩
    · exact ih hm _ old

def SamePrefix (w q : V) := ∀ i : Fin 16, w.getLsbD i.val = q.getLsbD i.val

lemma prefix_of_rows {w q : V}
    (h : ∀ u v : Fin 4, atRow ⟨4*u.val+v.val,by omega⟩ w = atRow ⟨4*u.val+v.val,by omega⟩ q) :
    SamePrefix w q := by
  intro i
  have he := h ⟨i.val / 4,by omega⟩ ⟨i.val % 4,by omega⟩
  simpa only [atRow,show 4 * (i.val / 4) + i.val % 4 = i.val by omega] using he

lemma prefix_useful {w q : V} (pr : SamePrefix w q) (zero : ¬ SamePrefix 0 q)
    (one : ¬ SamePrefix (BitVec.allOnes 18) q) : useful w :=
  ⟨fun eq => zero (eq ▸ pr),fun eq => one (eq ▸ pr)⟩

lemma ordered_word {w q : V} (pr : SamePrefix w q) (ord : Orders w) (hq : q=a ∨ q=b) : w=q := by
  obtain ⟨o1,o2,o3,o4⟩ := ord
  have no {i j : ℕ} (o : MonoAt i j w) (hj : w.getLsbD j=false) : w.getLsbD i=false := by
    cases h : w.getLsbD i with
    | false => rfl
    | true => exact False.elim (by have := o h; simp_all)
  have tail : w.getLsbD 16=false ∧ w.getLsbD 17=false := by
    rcases hq with rfl | rfl
    · exact ⟨no o2 (pr 3),no o4 (pr 12)⟩
    · exact ⟨no o1 (pr 0),no o3 (pr 0)⟩
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases old : i<16
  · exact pr ⟨i,old⟩
  · have cases : i=16 ∨ i=17 := by omega
    rcases hq with rfl | rfl <;> rcases cases with rfl | rfl <;> first | exact tail.1 | exact tail.2

lemma augmented_circuit (C : Circuit) (mono : Monotone2 C) (j : ℕ)
    (pos : Represents (fun u v : Fin 4 => (311 : ℕ).testBit (4*u.val+v.val)) C)
    (neg : Represents (fun u v : Fin 4 => !(311 : ℕ).testBit (4*u.val+v.val)) {C with output:=j}) :
    Live C.size base := by
  let w := C.gates.foldl advance src
  have pp : SamePrefix (w.getD C.output 0) a := prefix_of_rows fun u v =>
    (evalWord C mono u v).trans ((pos u v).trans (posTable u v).symm)
  have pn : SamePrefix (w.getD j 0) b := prefix_of_rows fun u v =>
    (evalWord {C with output:=j} mono u v).trans ((neg u v).trans (negTable u v).symm)
  obtain ⟨k,t,small,made,contains⟩ := tape_program C.gates (monoGated C mono) src 0 base rfl
    (fun _ h _ => List.mem_toFinset.mpr h)
  have member (i : ℕ) (good : useful (w.getD i 0)) : w.getD i 0 ∈ t := by
    rcases lookupMem w i with h | h
    · exact (good.1 h).elim
    · exact contains _ h good
  have hp := member _ (prefix_useful pp (by unfold SamePrefix; decide) (by unfold SamePrefix; decide))
  have hn := member _ (prefix_useful pn (by unfold SamePrefix; decide) (by unfold SamePrefix; decide))
  have p := ordered_word pp (made_orders made _ hp) (.inl rfl)
  have n := ordered_word pn (made_orders made _ hn) (.inr rfl)
  have incl : goals ⊆ t := Finset.insert_subset (p ▸ hp) (Finset.singleton_subset_iff.mpr (n ▸ hn))
  obtain ⟨s,sub,h⟩ := compress made incl (show Live 0 goals from rfl)
  exact live_pad (live_from_core sub h) (by simpa [Circuit.size] using small)

def sampleIndex (i : Fin 16) : Option (Fin 18) :=
  if i.val / 4 < 3 ∧ i.val % 4 < 3 then some ⟨i.val,by omega⟩
  else if i.val=3 then some 16 else if i.val=12 then some 17 else none

def project (w : V) : BitVec 16 :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin 16 =>
    ((sampleIndex i).map (fun j => w.getLsbD j.val)).getD false)).setWidth 16

lemma project_bit (w : V) (i : Fin 16) : (project w).getLsbD i.val =
    ((sampleIndex i).map (fun j => w.getLsbD j.val)).getD false := by
  simp only [project,BitVec.getLsbD_setWidth,i.isLt,decide_true,Bool.true_and,
    BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp

lemma project_op {x y z : V} (h : operation x y z) : bitOp (project x) (project y) (project z) := by
  rcases h with rfl | rfl
  · left
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [project_bit _ (⟨i,hi⟩ : Fin 16),BitVec.getLsbD_and]
    cases sampleIndex ⟨i,hi⟩ <;> simp
  · right
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [project_bit _ (⟨i,hi⟩ : Fin 16),BitVec.getLsbD_or]
    cases sampleIndex ⟨i,hi⟩ <;> simp

theorem muted_necessary (C : Circuit) (mono : Monotone2 C) (j : ℕ) (size : C.size ≤ 12)
    (pos : Represents (fun u v : Fin 4 => (311 : ℕ).testBit (4*u.val+v.val)) C)
    (neg : Represents (fun u v : Fin 4 => !(311 : ℕ).testBit (4*u.val+v.val)) {C with output:=j}) :
    ∃ t ⊆ ({15,112,1792,4369,546,1092} : Finset (BitVec 16)),
      projectedLive (311 : BitVec 16) 1600 10 t := by
  have live := live_pad (augmented_circuit C mono j pos neg) size
  obtain ⟨_,t,sub,final⟩ := projected_necessary project project_op (by decide) (by decide) live
  have a_eq : project a = 311 := by decide
  have b_eq : project b = 1600 := by decide
  have count : constCount project base = 2 := by decide
  have gens : generators project base = {15,112,1792,4369,546,1092} := by decide
  rw [a_eq,b_eq,count] at final
  exact ⟨t,gens ▸ sub,final⟩

def sparseBase : Finset (BitVec 16) := {15,112,1792,4369,546,1092}

def gapAt (u v : Fin 16) (w : BitVec 16) : Prop :=
  w.getLsbD u.val=true ∧ w.getLsbD v.val=false

lemma gap_parent {u v : Fin 16} {x y z : BitVec 16} (op : bitOp x y z) (gap : gapAt u v z) :
    gapAt u v x ∨ gapAt u v y := by
  rcases op with rfl | rfl <;> unfold gapAt at * <;>
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_or,Bool.and_eq_true,Bool.or_eq_true,
      Bool.and_eq_false_iff,Bool.or_eq_false_iff] at * <;> tauto

lemma gap_live {k : ℕ} {t : Finset (BitVec 16)} (live : projectedLive (311 : BitVec 16) 1600 k t)
    (u v : Fin 16) (gap : gapAt u v 311) : ∃ w ∈ t, gapAt u v w := by
  induction k generalizing t with
  | zero => change t = {311,1600} at live; exact ⟨311,by simp [live],gap⟩
  | succ k ih =>
    rcases live with live | ⟨x,y,z,r,_,op,_,rfl,h⟩
    · exact ih live
    obtain ⟨w,mem,cover⟩ := ih h
    rcases Finset.mem_insert.mp mem with rfl | old
    · rcases gap_parent op cover with hx | hy
      · exact ⟨x,by simp,hx⟩
      · exact ⟨y,by simp,hy⟩
    · exact ⟨w,by simp [old],cover⟩

lemma all_six {k : ℕ} {t : Finset (BitVec 16)} (sub : t ⊆ sparseBase)
    (live : projectedLive (311 : BitVec 16) 1600 k t) : t = sparseBase := by
  refine Finset.Subset.antisymm sub ?_
  have force (x : BitVec 16) (u v : Fin 16) (gap : gapAt u v 311)
      (unique : ∀ y ∈ sparseBase, gapAt u v y → y=x) : x ∈ t := by
    obtain ⟨w,mem,covers⟩ := gap_live live u v gap
    exact unique w (sub mem) covers ▸ mem
  intro x hx
  simp only [sparseBase,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  case' inl => apply force _ 2 6
  case' inr.inl => apply force _ 5 9
  case' inr.inr.inl => apply force _ 8 12
  case' inr.inr.inr.inl => apply force _ 8 9
  case' inr.inr.inr.inr.inl => apply force _ 5 6
  case' inr.inr.inr.inr.inr => apply force _ 2 3
  all_goals first
    | (intro y hy; simp only [sparseBase,Finset.mem_insert,Finset.mem_singleton] at hy;
       rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> unfold gapAt <;> decide)
    | (unfold gapAt; decide)

theorem muted_full (C : Circuit) (mono : Monotone2 C) (j : ℕ) (size : C.size ≤ 12)
    (pos : Represents (fun u v : Fin 4 => (311 : ℕ).testBit (4*u.val+v.val)) C)
    (neg : Represents (fun u v : Fin 4 => !(311 : ℕ).testBit (4*u.val+v.val)) {C with output:=j}) :
    projectedLive (311 : BitVec 16) 1600 10 sparseBase := by
  obtain ⟨t,sub,live⟩ := muted_necessary C mono j size pos neg
  exact all_six sub live ▸ live

end PEqualNP.Outside.L_clb_146.Muted

namespace PEqualNP.Outside.L_clb_146

lemma residual_of_projected {k : ℕ} {s : Finset (BitVec 16)}
    (h : Muted.projectedLive (311 : BitVec 16) 1600 k s) : Residual.Live k s := by
  induction k generalizing s with
  | zero => exact h
  | succ k ih =>
    rcases h with h | ⟨x,y,z,r,diff,op,fresh,src,tail⟩
    · exact .inl (ih h)
    · exact .inr ⟨x,y,z,r,diff,op,fresh,src,ih tail⟩

theorem posted_of_residual (excluded : ¬ Residual.Live 10 Residual.base) :
    ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
      C.size ≤ 12 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧
      PEqualNP.Represents.Represents (fun u v : Fin 4 => (311 : ℕ).testBit (4 * u.val + v.val)) C ∧
      PEqualNP.Represents.Represents (fun u v : Fin 4 => !((311 : ℕ).testBit (4 * u.val + v.val)))
        { C with output := j }) := by
  rintro ⟨C,mono,size,_,j,_,pos,neg⟩
  have h := residual_of_projected (Muted.muted_full C mono j size pos neg)
  have eq : Muted.sparseBase = Residual.base := by decide
  exact excluded (eq ▸ h)

end PEqualNP.Outside.L_clb_146

namespace PEqualNP.Outside.L_clb_146.Residual

theorem batch0_0 : RowsChecked 0 0 0 := sharedChunk (count:=0) (by decide +kernel)

theorem deadLayer0 : LayerDead 0 := deadZero batch0_0

theorem batch1_0 : RowsChecked 1 0 0 := sharedChunk (count:=0) (by decide +kernel)

theorem deadLayer1 : LayerDead 1 := deadSucc deadLayer0 batch1_0

theorem batch2_0 : RowsChecked 2 0 8 := sharedChunk (count:=8) (by decide +kernel)

theorem deadLayer2 : LayerDead 2 := deadSucc deadLayer1 batch2_0

theorem batch3_0 : RowsChecked 3 0 8 := sharedChunk (count:=8) (by decide +kernel)

theorem batch3_8 : RowsChecked 3 8 16 := sharedChunk (count:=8) (by decide +kernel)

theorem batch3_16 : RowsChecked 3 16 24 := sharedChunk (count:=8) (by decide +kernel)

theorem batch3_24 : RowsChecked 3 24 32 := sharedChunk (count:=8) (by decide +kernel)

theorem batch3_32 : RowsChecked 3 32 40 := sharedChunk (count:=8) (by decide +kernel)

theorem batch3_40 : RowsChecked 3 40 48 := sharedChunk (count:=8) (by decide +kernel)

theorem batch3_48 : RowsChecked 3 48 56 := sharedChunk (count:=8) (by decide +kernel)

theorem batch3_56 : RowsChecked 3 56 64 := sharedChunk (count:=8) (by decide +kernel)

theorem batch3_64 : RowsChecked 3 64 72 := sharedChunk (count:=8) (by decide +kernel)

theorem batch3_72 : RowsChecked 3 72 80 := sharedChunk (count:=8) (by decide +kernel)

theorem batch3_80 : RowsChecked 3 80 88 := sharedChunk (count:=8) (by decide +kernel)

theorem batch3_88 : RowsChecked 3 88 91 := sharedChunk (count:=3) (by decide +kernel)

theorem deadLayer3 : LayerDead 3 := deadSucc deadLayer2 (checkedJoin (checkedJoin (checkedJoin batch3_0 (checkedJoin batch3_8 batch3_16)) (checkedJoin batch3_24 (checkedJoin batch3_32 batch3_40))) (checkedJoin (checkedJoin batch3_48 (checkedJoin batch3_56 batch3_64)) (checkedJoin batch3_72 (checkedJoin batch3_80 batch3_88))))

theorem batch4_0 : RowsChecked 4 0 8 := sharedChunk (count:=8) (by decide +kernel)

theorem batch4_8 : RowsChecked 4 8 16 := sharedChunk (count:=8) (by decide +kernel)

theorem batch4_16 : RowsChecked 4 16 24 := sharedChunk (count:=8) (by decide +kernel)

theorem batch4_24 : RowsChecked 4 24 32 := sharedChunk (count:=8) (by decide +kernel)

theorem batch4_32 : RowsChecked 4 32 40 := sharedChunk (count:=8) (by decide +kernel)

theorem batch4_40 : RowsChecked 4 40 48 := sharedChunk (count:=8) (by decide +kernel)

theorem batch4_48 : RowsChecked 4 48 56 := sharedChunk (count:=8) (by decide +kernel)

theorem batch4_56 : RowsChecked 4 56 64 := sharedChunk (count:=8) (by decide +kernel)

theorem batch4_64 : RowsChecked 4 64 72 := sharedChunk (count:=8) (by decide +kernel)

theorem batch4_72 : RowsChecked 4 72 80 := sharedChunk (count:=8) (by decide +kernel)

theorem batch4_80 : RowsChecked 4 80 88 := sharedChunk (count:=8) (by decide +kernel)

theorem batch4_88 : RowsChecked 4 88 96 := sharedChunk (count:=8) (by decide +kernel)

theorem batch4_96 : RowsChecked 4 96 104 := sharedChunk (count:=8) (by decide +kernel)

theorem batch4_104 : RowsChecked 4 104 112 := sharedChunk (count:=8) (by decide +kernel)

theorem batch4_112 : RowsChecked 4 112 120 := sharedChunk (count:=8) (by decide +kernel)

theorem batch4_120 : RowsChecked 4 120 128 := sharedChunk (count:=8) (by decide +kernel)

theorem batch4_128 : RowsChecked 4 128 136 := sharedChunk (count:=8) (by decide +kernel)

theorem batch4_136 : RowsChecked 4 136 144 := sharedChunk (count:=8) (by decide +kernel)

theorem batch4_144 : RowsChecked 4 144 152 := sharedChunk (count:=8) (by decide +kernel)

theorem batch4_152 : RowsChecked 4 152 160 := sharedChunk (count:=8) (by decide +kernel)

theorem batch4_160 : RowsChecked 4 160 168 := sharedChunk (count:=8) (by decide +kernel)

theorem batch4_168 : RowsChecked 4 168 176 := sharedChunk (count:=8) (by decide +kernel)

theorem batch4_176 : RowsChecked 4 176 184 := sharedChunk (count:=8) (by decide +kernel)

theorem batch4_184 : RowsChecked 4 184 192 := sharedChunk (count:=8) (by decide +kernel)

theorem batch4_192 : RowsChecked 4 192 200 := sharedChunk (count:=8) (by decide +kernel)

theorem batch4_200 : RowsChecked 4 200 208 := sharedChunk (count:=8) (by decide +kernel)

theorem batch4_208 : RowsChecked 4 208 216 := sharedChunk (count:=8) (by decide +kernel)

theorem batch4_216 : RowsChecked 4 216 224 := sharedChunk (count:=8) (by decide +kernel)

theorem batch4_224 : RowsChecked 4 224 232 := sharedChunk (count:=8) (by decide +kernel)

theorem batch4_232 : RowsChecked 4 232 240 := sharedChunk (count:=8) (by decide +kernel)

theorem batch4_240 : RowsChecked 4 240 248 := sharedChunk (count:=8) (by decide +kernel)

theorem batch4_248 : RowsChecked 4 248 256 := sharedChunk (count:=8) (by decide +kernel)

theorem batch4_256 : RowsChecked 4 256 264 := sharedChunk (count:=8) (by decide +kernel)

theorem batch4_264 : RowsChecked 4 264 272 := sharedChunk (count:=8) (by decide +kernel)

theorem batch4_272 : RowsChecked 4 272 280 := sharedChunk (count:=8) (by decide +kernel)

theorem batch4_280 : RowsChecked 4 280 288 := sharedChunk (count:=8) (by decide +kernel)

theorem batch4_288 : RowsChecked 4 288 296 := sharedChunk (count:=8) (by decide +kernel)

theorem batch4_296 : RowsChecked 4 296 304 := sharedChunk (count:=8) (by decide +kernel)

theorem batch4_304 : RowsChecked 4 304 312 := sharedChunk (count:=8) (by decide +kernel)

theorem batch4_312 : RowsChecked 4 312 320 := sharedChunk (count:=8) (by decide +kernel)

theorem batch4_320 : RowsChecked 4 320 328 := sharedChunk (count:=8) (by decide +kernel)

theorem batch4_328 : RowsChecked 4 328 336 := sharedChunk (count:=8) (by decide +kernel)

theorem batch4_336 : RowsChecked 4 336 344 := sharedChunk (count:=8) (by decide +kernel)

theorem batch4_344 : RowsChecked 4 344 352 := sharedChunk (count:=8) (by decide +kernel)

theorem batch4_352 : RowsChecked 4 352 360 := sharedChunk (count:=8) (by decide +kernel)

theorem batch4_360 : RowsChecked 4 360 368 := sharedChunk (count:=8) (by decide +kernel)

theorem batch4_368 : RowsChecked 4 368 373 := sharedChunk (count:=5) (by decide +kernel)

theorem deadLayer4 : LayerDead 4 := deadSucc deadLayer3 (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin batch4_0 batch4_8) (checkedJoin batch4_16 (checkedJoin batch4_24 batch4_32))) (checkedJoin (checkedJoin batch4_40 (checkedJoin batch4_48 batch4_56)) (checkedJoin batch4_64 (checkedJoin batch4_72 batch4_80)))) (checkedJoin (checkedJoin (checkedJoin batch4_88 (checkedJoin batch4_96 batch4_104)) (checkedJoin batch4_112 (checkedJoin batch4_120 batch4_128))) (checkedJoin (checkedJoin batch4_136 (checkedJoin batch4_144 batch4_152)) (checkedJoin batch4_160 (checkedJoin batch4_168 batch4_176))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin batch4_184 (checkedJoin batch4_192 batch4_200)) (checkedJoin batch4_208 (checkedJoin batch4_216 batch4_224))) (checkedJoin (checkedJoin batch4_232 (checkedJoin batch4_240 batch4_248)) (checkedJoin batch4_256 (checkedJoin batch4_264 batch4_272)))) (checkedJoin (checkedJoin (checkedJoin batch4_280 (checkedJoin batch4_288 batch4_296)) (checkedJoin batch4_304 (checkedJoin batch4_312 batch4_320))) (checkedJoin (checkedJoin batch4_328 (checkedJoin batch4_336 batch4_344)) (checkedJoin batch4_352 (checkedJoin batch4_360 batch4_368))))))

theorem batch5_0 : RowsChecked 5 0 8 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_8 : RowsChecked 5 8 16 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_16 : RowsChecked 5 16 24 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_24 : RowsChecked 5 24 32 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_32 : RowsChecked 5 32 40 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_40 : RowsChecked 5 40 48 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_48 : RowsChecked 5 48 56 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_56 : RowsChecked 5 56 64 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_64 : RowsChecked 5 64 72 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_72 : RowsChecked 5 72 80 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_80 : RowsChecked 5 80 88 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_88 : RowsChecked 5 88 96 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_96 : RowsChecked 5 96 104 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_104 : RowsChecked 5 104 112 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_112 : RowsChecked 5 112 120 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_120 : RowsChecked 5 120 128 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_128 : RowsChecked 5 128 136 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_136 : RowsChecked 5 136 144 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_144 : RowsChecked 5 144 152 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_152 : RowsChecked 5 152 160 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_160 : RowsChecked 5 160 168 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_168 : RowsChecked 5 168 176 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_176 : RowsChecked 5 176 184 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_184 : RowsChecked 5 184 192 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_192 : RowsChecked 5 192 200 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_200 : RowsChecked 5 200 208 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_208 : RowsChecked 5 208 216 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_216 : RowsChecked 5 216 224 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_224 : RowsChecked 5 224 232 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_232 : RowsChecked 5 232 240 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_240 : RowsChecked 5 240 248 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_248 : RowsChecked 5 248 256 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_256 : RowsChecked 5 256 264 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_264 : RowsChecked 5 264 272 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_272 : RowsChecked 5 272 280 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_280 : RowsChecked 5 280 288 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_288 : RowsChecked 5 288 296 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_296 : RowsChecked 5 296 304 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_304 : RowsChecked 5 304 312 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_312 : RowsChecked 5 312 320 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_320 : RowsChecked 5 320 328 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_328 : RowsChecked 5 328 336 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_336 : RowsChecked 5 336 344 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_344 : RowsChecked 5 344 352 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_352 : RowsChecked 5 352 360 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_360 : RowsChecked 5 360 368 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_368 : RowsChecked 5 368 376 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_376 : RowsChecked 5 376 384 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_384 : RowsChecked 5 384 392 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_392 : RowsChecked 5 392 400 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_400 : RowsChecked 5 400 408 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_408 : RowsChecked 5 408 416 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_416 : RowsChecked 5 416 424 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_424 : RowsChecked 5 424 432 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_432 : RowsChecked 5 432 440 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_440 : RowsChecked 5 440 448 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_448 : RowsChecked 5 448 456 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_456 : RowsChecked 5 456 464 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_464 : RowsChecked 5 464 472 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_472 : RowsChecked 5 472 480 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_480 : RowsChecked 5 480 488 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_488 : RowsChecked 5 488 496 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_496 : RowsChecked 5 496 504 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_504 : RowsChecked 5 504 512 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_512 : RowsChecked 5 512 520 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_520 : RowsChecked 5 520 528 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_528 : RowsChecked 5 528 536 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_536 : RowsChecked 5 536 544 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_544 : RowsChecked 5 544 552 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_552 : RowsChecked 5 552 560 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_560 : RowsChecked 5 560 568 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_568 : RowsChecked 5 568 576 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_576 : RowsChecked 5 576 584 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_584 : RowsChecked 5 584 592 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_592 : RowsChecked 5 592 600 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_600 : RowsChecked 5 600 608 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_608 : RowsChecked 5 608 616 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_616 : RowsChecked 5 616 624 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_624 : RowsChecked 5 624 632 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_632 : RowsChecked 5 632 640 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_640 : RowsChecked 5 640 648 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_648 : RowsChecked 5 648 656 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_656 : RowsChecked 5 656 664 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_664 : RowsChecked 5 664 672 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_672 : RowsChecked 5 672 680 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_680 : RowsChecked 5 680 688 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_688 : RowsChecked 5 688 696 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_696 : RowsChecked 5 696 704 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_704 : RowsChecked 5 704 712 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_712 : RowsChecked 5 712 720 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_720 : RowsChecked 5 720 728 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_728 : RowsChecked 5 728 736 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_736 : RowsChecked 5 736 744 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_744 : RowsChecked 5 744 752 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_752 : RowsChecked 5 752 760 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_760 : RowsChecked 5 760 768 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_768 : RowsChecked 5 768 776 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_776 : RowsChecked 5 776 784 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_784 : RowsChecked 5 784 792 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_792 : RowsChecked 5 792 800 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_800 : RowsChecked 5 800 808 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_808 : RowsChecked 5 808 816 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_816 : RowsChecked 5 816 824 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_824 : RowsChecked 5 824 832 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_832 : RowsChecked 5 832 840 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_840 : RowsChecked 5 840 848 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_848 : RowsChecked 5 848 856 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_856 : RowsChecked 5 856 864 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_864 : RowsChecked 5 864 872 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_872 : RowsChecked 5 872 880 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_880 : RowsChecked 5 880 888 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_888 : RowsChecked 5 888 896 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_896 : RowsChecked 5 896 904 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_904 : RowsChecked 5 904 912 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_912 : RowsChecked 5 912 920 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_920 : RowsChecked 5 920 928 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_928 : RowsChecked 5 928 936 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_936 : RowsChecked 5 936 944 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_944 : RowsChecked 5 944 952 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_952 : RowsChecked 5 952 960 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_960 : RowsChecked 5 960 968 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_968 : RowsChecked 5 968 976 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_976 : RowsChecked 5 976 984 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_984 : RowsChecked 5 984 992 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_992 : RowsChecked 5 992 1000 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_1000 : RowsChecked 5 1000 1008 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_1008 : RowsChecked 5 1008 1016 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_1016 : RowsChecked 5 1016 1024 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_1024 : RowsChecked 5 1024 1032 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_1032 : RowsChecked 5 1032 1040 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_1040 : RowsChecked 5 1040 1048 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_1048 : RowsChecked 5 1048 1056 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_1056 : RowsChecked 5 1056 1064 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_1064 : RowsChecked 5 1064 1072 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_1072 : RowsChecked 5 1072 1080 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_1080 : RowsChecked 5 1080 1088 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_1088 : RowsChecked 5 1088 1096 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_1096 : RowsChecked 5 1096 1104 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_1104 : RowsChecked 5 1104 1112 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_1112 : RowsChecked 5 1112 1120 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_1120 : RowsChecked 5 1120 1128 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_1128 : RowsChecked 5 1128 1136 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_1136 : RowsChecked 5 1136 1144 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_1144 : RowsChecked 5 1144 1152 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_1152 : RowsChecked 5 1152 1160 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_1160 : RowsChecked 5 1160 1168 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_1168 : RowsChecked 5 1168 1176 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_1176 : RowsChecked 5 1176 1184 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_1184 : RowsChecked 5 1184 1192 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_1192 : RowsChecked 5 1192 1200 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_1200 : RowsChecked 5 1200 1208 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_1208 : RowsChecked 5 1208 1216 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_1216 : RowsChecked 5 1216 1224 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_1224 : RowsChecked 5 1224 1232 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_1232 : RowsChecked 5 1232 1240 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_1240 : RowsChecked 5 1240 1248 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_1248 : RowsChecked 5 1248 1256 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_1256 : RowsChecked 5 1256 1264 := sharedChunk (count:=8) (by decide +kernel)

theorem batch5_1264 : RowsChecked 5 1264 1272 := sharedChunk (count:=8) (by decide +kernel)

theorem deadLayer5 : LayerDead 5 := deadSucc deadLayer4 (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin batch5_0 batch5_8) (checkedJoin batch5_16 batch5_24)) (checkedJoin (checkedJoin batch5_32 batch5_40) (checkedJoin batch5_48 (checkedJoin batch5_56 batch5_64)))) (checkedJoin (checkedJoin (checkedJoin batch5_72 batch5_80) (checkedJoin batch5_88 (checkedJoin batch5_96 batch5_104))) (checkedJoin (checkedJoin batch5_112 batch5_120) (checkedJoin batch5_128 (checkedJoin batch5_136 batch5_144))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin batch5_152 batch5_160) (checkedJoin batch5_168 (checkedJoin batch5_176 batch5_184))) (checkedJoin (checkedJoin batch5_192 batch5_200) (checkedJoin batch5_208 (checkedJoin batch5_216 batch5_224)))) (checkedJoin (checkedJoin (checkedJoin batch5_232 batch5_240) (checkedJoin batch5_248 (checkedJoin batch5_256 batch5_264))) (checkedJoin (checkedJoin batch5_272 batch5_280) (checkedJoin batch5_288 (checkedJoin batch5_296 batch5_304)))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin batch5_312 batch5_320) (checkedJoin batch5_328 (checkedJoin batch5_336 batch5_344))) (checkedJoin (checkedJoin batch5_352 batch5_360) (checkedJoin batch5_368 (checkedJoin batch5_376 batch5_384)))) (checkedJoin (checkedJoin (checkedJoin batch5_392 batch5_400) (checkedJoin batch5_408 (checkedJoin batch5_416 batch5_424))) (checkedJoin (checkedJoin batch5_432 batch5_440) (checkedJoin batch5_448 (checkedJoin batch5_456 batch5_464))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin batch5_472 batch5_480) (checkedJoin batch5_488 (checkedJoin batch5_496 batch5_504))) (checkedJoin (checkedJoin batch5_512 batch5_520) (checkedJoin batch5_528 (checkedJoin batch5_536 batch5_544)))) (checkedJoin (checkedJoin (checkedJoin batch5_552 batch5_560) (checkedJoin batch5_568 (checkedJoin batch5_576 batch5_584))) (checkedJoin (checkedJoin batch5_592 batch5_600) (checkedJoin batch5_608 (checkedJoin batch5_616 batch5_624))))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin batch5_632 batch5_640) (checkedJoin batch5_648 (checkedJoin batch5_656 batch5_664))) (checkedJoin (checkedJoin batch5_672 batch5_680) (checkedJoin batch5_688 (checkedJoin batch5_696 batch5_704)))) (checkedJoin (checkedJoin (checkedJoin batch5_712 batch5_720) (checkedJoin batch5_728 (checkedJoin batch5_736 batch5_744))) (checkedJoin (checkedJoin batch5_752 batch5_760) (checkedJoin batch5_768 (checkedJoin batch5_776 batch5_784))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin batch5_792 batch5_800) (checkedJoin batch5_808 (checkedJoin batch5_816 batch5_824))) (checkedJoin (checkedJoin batch5_832 batch5_840) (checkedJoin batch5_848 (checkedJoin batch5_856 batch5_864)))) (checkedJoin (checkedJoin (checkedJoin batch5_872 batch5_880) (checkedJoin batch5_888 (checkedJoin batch5_896 batch5_904))) (checkedJoin (checkedJoin batch5_912 batch5_920) (checkedJoin batch5_928 (checkedJoin batch5_936 batch5_944)))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin batch5_952 batch5_960) (checkedJoin batch5_968 (checkedJoin batch5_976 batch5_984))) (checkedJoin (checkedJoin batch5_992 batch5_1000) (checkedJoin batch5_1008 (checkedJoin batch5_1016 batch5_1024)))) (checkedJoin (checkedJoin (checkedJoin batch5_1032 batch5_1040) (checkedJoin batch5_1048 (checkedJoin batch5_1056 batch5_1064))) (checkedJoin (checkedJoin batch5_1072 batch5_1080) (checkedJoin batch5_1088 (checkedJoin batch5_1096 batch5_1104))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin batch5_1112 batch5_1120) (checkedJoin batch5_1128 (checkedJoin batch5_1136 batch5_1144))) (checkedJoin (checkedJoin batch5_1152 batch5_1160) (checkedJoin batch5_1168 (checkedJoin batch5_1176 batch5_1184)))) (checkedJoin (checkedJoin (checkedJoin batch5_1192 batch5_1200) (checkedJoin batch5_1208 (checkedJoin batch5_1216 batch5_1224))) (checkedJoin (checkedJoin batch5_1232 batch5_1240) (checkedJoin batch5_1248 (checkedJoin batch5_1256 batch5_1264))))))))

theorem batch6_0 : RowsChecked 6 0 8 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_8 : RowsChecked 6 8 16 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_16 : RowsChecked 6 16 24 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_24 : RowsChecked 6 24 32 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_32 : RowsChecked 6 32 40 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_40 : RowsChecked 6 40 48 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_48 : RowsChecked 6 48 56 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_56 : RowsChecked 6 56 64 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_64 : RowsChecked 6 64 72 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_72 : RowsChecked 6 72 80 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_80 : RowsChecked 6 80 88 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_88 : RowsChecked 6 88 96 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_96 : RowsChecked 6 96 104 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_104 : RowsChecked 6 104 112 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_112 : RowsChecked 6 112 120 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_120 : RowsChecked 6 120 128 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_128 : RowsChecked 6 128 136 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_136 : RowsChecked 6 136 144 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_144 : RowsChecked 6 144 152 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_152 : RowsChecked 6 152 160 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_160 : RowsChecked 6 160 168 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_168 : RowsChecked 6 168 176 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_176 : RowsChecked 6 176 184 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_184 : RowsChecked 6 184 192 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_192 : RowsChecked 6 192 200 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_200 : RowsChecked 6 200 208 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_208 : RowsChecked 6 208 216 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_216 : RowsChecked 6 216 224 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_224 : RowsChecked 6 224 232 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_232 : RowsChecked 6 232 240 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_240 : RowsChecked 6 240 248 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_248 : RowsChecked 6 248 256 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_256 : RowsChecked 6 256 264 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_264 : RowsChecked 6 264 272 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_272 : RowsChecked 6 272 280 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_280 : RowsChecked 6 280 288 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_288 : RowsChecked 6 288 296 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_296 : RowsChecked 6 296 304 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_304 : RowsChecked 6 304 312 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_312 : RowsChecked 6 312 320 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_320 : RowsChecked 6 320 328 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_328 : RowsChecked 6 328 336 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_336 : RowsChecked 6 336 344 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_344 : RowsChecked 6 344 352 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_352 : RowsChecked 6 352 360 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_360 : RowsChecked 6 360 368 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_368 : RowsChecked 6 368 376 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_376 : RowsChecked 6 376 384 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_384 : RowsChecked 6 384 392 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_392 : RowsChecked 6 392 400 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_400 : RowsChecked 6 400 408 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_408 : RowsChecked 6 408 416 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_416 : RowsChecked 6 416 424 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_424 : RowsChecked 6 424 432 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_432 : RowsChecked 6 432 440 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_440 : RowsChecked 6 440 448 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_448 : RowsChecked 6 448 456 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_456 : RowsChecked 6 456 464 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_464 : RowsChecked 6 464 472 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_472 : RowsChecked 6 472 480 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_480 : RowsChecked 6 480 488 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_488 : RowsChecked 6 488 496 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_496 : RowsChecked 6 496 504 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_504 : RowsChecked 6 504 512 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_512 : RowsChecked 6 512 520 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_520 : RowsChecked 6 520 528 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_528 : RowsChecked 6 528 536 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_536 : RowsChecked 6 536 544 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_544 : RowsChecked 6 544 552 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_552 : RowsChecked 6 552 560 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_560 : RowsChecked 6 560 568 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_568 : RowsChecked 6 568 576 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_576 : RowsChecked 6 576 584 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_584 : RowsChecked 6 584 592 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_592 : RowsChecked 6 592 600 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_600 : RowsChecked 6 600 608 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_608 : RowsChecked 6 608 616 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_616 : RowsChecked 6 616 624 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_624 : RowsChecked 6 624 632 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_632 : RowsChecked 6 632 640 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_640 : RowsChecked 6 640 648 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_648 : RowsChecked 6 648 656 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_656 : RowsChecked 6 656 664 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_664 : RowsChecked 6 664 672 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_672 : RowsChecked 6 672 680 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_680 : RowsChecked 6 680 688 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_688 : RowsChecked 6 688 696 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_696 : RowsChecked 6 696 704 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_704 : RowsChecked 6 704 712 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_712 : RowsChecked 6 712 720 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_720 : RowsChecked 6 720 728 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_728 : RowsChecked 6 728 736 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_736 : RowsChecked 6 736 744 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_744 : RowsChecked 6 744 752 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_752 : RowsChecked 6 752 760 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_760 : RowsChecked 6 760 768 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_768 : RowsChecked 6 768 776 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_776 : RowsChecked 6 776 784 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_784 : RowsChecked 6 784 792 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_792 : RowsChecked 6 792 800 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_800 : RowsChecked 6 800 808 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_808 : RowsChecked 6 808 816 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_816 : RowsChecked 6 816 824 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_824 : RowsChecked 6 824 832 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_832 : RowsChecked 6 832 840 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_840 : RowsChecked 6 840 848 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_848 : RowsChecked 6 848 856 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_856 : RowsChecked 6 856 864 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_864 : RowsChecked 6 864 872 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_872 : RowsChecked 6 872 880 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_880 : RowsChecked 6 880 888 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_888 : RowsChecked 6 888 896 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_896 : RowsChecked 6 896 904 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_904 : RowsChecked 6 904 912 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_912 : RowsChecked 6 912 920 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_920 : RowsChecked 6 920 928 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_928 : RowsChecked 6 928 936 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_936 : RowsChecked 6 936 944 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_944 : RowsChecked 6 944 952 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_952 : RowsChecked 6 952 960 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_960 : RowsChecked 6 960 968 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_968 : RowsChecked 6 968 976 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_976 : RowsChecked 6 976 984 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_984 : RowsChecked 6 984 992 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_992 : RowsChecked 6 992 1000 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1000 : RowsChecked 6 1000 1008 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1008 : RowsChecked 6 1008 1016 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1016 : RowsChecked 6 1016 1024 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1024 : RowsChecked 6 1024 1032 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1032 : RowsChecked 6 1032 1040 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1040 : RowsChecked 6 1040 1048 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1048 : RowsChecked 6 1048 1056 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1056 : RowsChecked 6 1056 1064 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1064 : RowsChecked 6 1064 1072 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1072 : RowsChecked 6 1072 1080 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1080 : RowsChecked 6 1080 1088 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1088 : RowsChecked 6 1088 1096 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1096 : RowsChecked 6 1096 1104 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1104 : RowsChecked 6 1104 1112 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1112 : RowsChecked 6 1112 1120 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1120 : RowsChecked 6 1120 1128 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1128 : RowsChecked 6 1128 1136 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1136 : RowsChecked 6 1136 1144 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1144 : RowsChecked 6 1144 1152 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1152 : RowsChecked 6 1152 1160 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1160 : RowsChecked 6 1160 1168 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1168 : RowsChecked 6 1168 1176 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1176 : RowsChecked 6 1176 1184 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1184 : RowsChecked 6 1184 1192 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1192 : RowsChecked 6 1192 1200 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1200 : RowsChecked 6 1200 1208 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1208 : RowsChecked 6 1208 1216 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1216 : RowsChecked 6 1216 1224 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1224 : RowsChecked 6 1224 1232 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1232 : RowsChecked 6 1232 1240 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1240 : RowsChecked 6 1240 1248 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1248 : RowsChecked 6 1248 1256 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1256 : RowsChecked 6 1256 1264 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1264 : RowsChecked 6 1264 1272 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1272 : RowsChecked 6 1272 1280 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1280 : RowsChecked 6 1280 1288 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1288 : RowsChecked 6 1288 1296 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1296 : RowsChecked 6 1296 1304 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1304 : RowsChecked 6 1304 1312 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1312 : RowsChecked 6 1312 1320 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1320 : RowsChecked 6 1320 1328 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1328 : RowsChecked 6 1328 1336 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1336 : RowsChecked 6 1336 1344 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1344 : RowsChecked 6 1344 1352 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1352 : RowsChecked 6 1352 1360 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1360 : RowsChecked 6 1360 1368 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1368 : RowsChecked 6 1368 1376 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1376 : RowsChecked 6 1376 1384 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1384 : RowsChecked 6 1384 1392 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1392 : RowsChecked 6 1392 1400 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1400 : RowsChecked 6 1400 1408 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1408 : RowsChecked 6 1408 1416 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1416 : RowsChecked 6 1416 1424 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1424 : RowsChecked 6 1424 1432 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1432 : RowsChecked 6 1432 1440 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1440 : RowsChecked 6 1440 1448 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1448 : RowsChecked 6 1448 1456 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1456 : RowsChecked 6 1456 1464 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1464 : RowsChecked 6 1464 1472 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1472 : RowsChecked 6 1472 1480 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1480 : RowsChecked 6 1480 1488 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1488 : RowsChecked 6 1488 1496 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1496 : RowsChecked 6 1496 1504 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1504 : RowsChecked 6 1504 1512 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1512 : RowsChecked 6 1512 1520 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1520 : RowsChecked 6 1520 1528 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1528 : RowsChecked 6 1528 1536 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1536 : RowsChecked 6 1536 1544 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1544 : RowsChecked 6 1544 1552 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1552 : RowsChecked 6 1552 1560 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1560 : RowsChecked 6 1560 1568 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1568 : RowsChecked 6 1568 1576 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1576 : RowsChecked 6 1576 1584 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1584 : RowsChecked 6 1584 1592 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1592 : RowsChecked 6 1592 1600 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1600 : RowsChecked 6 1600 1608 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1608 : RowsChecked 6 1608 1616 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1616 : RowsChecked 6 1616 1624 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1624 : RowsChecked 6 1624 1632 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1632 : RowsChecked 6 1632 1640 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1640 : RowsChecked 6 1640 1648 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1648 : RowsChecked 6 1648 1656 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1656 : RowsChecked 6 1656 1664 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1664 : RowsChecked 6 1664 1672 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1672 : RowsChecked 6 1672 1680 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1680 : RowsChecked 6 1680 1688 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1688 : RowsChecked 6 1688 1696 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1696 : RowsChecked 6 1696 1704 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1704 : RowsChecked 6 1704 1712 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1712 : RowsChecked 6 1712 1720 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1720 : RowsChecked 6 1720 1728 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1728 : RowsChecked 6 1728 1736 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1736 : RowsChecked 6 1736 1744 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1744 : RowsChecked 6 1744 1752 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1752 : RowsChecked 6 1752 1760 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1760 : RowsChecked 6 1760 1768 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1768 : RowsChecked 6 1768 1776 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1776 : RowsChecked 6 1776 1784 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1784 : RowsChecked 6 1784 1792 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1792 : RowsChecked 6 1792 1800 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1800 : RowsChecked 6 1800 1808 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1808 : RowsChecked 6 1808 1816 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1816 : RowsChecked 6 1816 1824 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1824 : RowsChecked 6 1824 1832 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1832 : RowsChecked 6 1832 1840 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1840 : RowsChecked 6 1840 1848 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1848 : RowsChecked 6 1848 1856 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1856 : RowsChecked 6 1856 1864 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1864 : RowsChecked 6 1864 1872 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1872 : RowsChecked 6 1872 1880 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1880 : RowsChecked 6 1880 1888 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1888 : RowsChecked 6 1888 1896 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1896 : RowsChecked 6 1896 1904 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1904 : RowsChecked 6 1904 1912 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1912 : RowsChecked 6 1912 1920 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1920 : RowsChecked 6 1920 1928 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1928 : RowsChecked 6 1928 1936 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1936 : RowsChecked 6 1936 1944 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1944 : RowsChecked 6 1944 1952 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1952 : RowsChecked 6 1952 1960 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1960 : RowsChecked 6 1960 1968 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1968 : RowsChecked 6 1968 1976 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1976 : RowsChecked 6 1976 1984 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1984 : RowsChecked 6 1984 1992 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_1992 : RowsChecked 6 1992 2000 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2000 : RowsChecked 6 2000 2008 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2008 : RowsChecked 6 2008 2016 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2016 : RowsChecked 6 2016 2024 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2024 : RowsChecked 6 2024 2032 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2032 : RowsChecked 6 2032 2040 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2040 : RowsChecked 6 2040 2048 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2048 : RowsChecked 6 2048 2056 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2056 : RowsChecked 6 2056 2064 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2064 : RowsChecked 6 2064 2072 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2072 : RowsChecked 6 2072 2080 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2080 : RowsChecked 6 2080 2088 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2088 : RowsChecked 6 2088 2096 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2096 : RowsChecked 6 2096 2104 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2104 : RowsChecked 6 2104 2112 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2112 : RowsChecked 6 2112 2120 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2120 : RowsChecked 6 2120 2128 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2128 : RowsChecked 6 2128 2136 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2136 : RowsChecked 6 2136 2144 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2144 : RowsChecked 6 2144 2152 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2152 : RowsChecked 6 2152 2160 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2160 : RowsChecked 6 2160 2168 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2168 : RowsChecked 6 2168 2176 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2176 : RowsChecked 6 2176 2184 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2184 : RowsChecked 6 2184 2192 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2192 : RowsChecked 6 2192 2200 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2200 : RowsChecked 6 2200 2208 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2208 : RowsChecked 6 2208 2216 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2216 : RowsChecked 6 2216 2224 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2224 : RowsChecked 6 2224 2232 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2232 : RowsChecked 6 2232 2240 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2240 : RowsChecked 6 2240 2248 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2248 : RowsChecked 6 2248 2256 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2256 : RowsChecked 6 2256 2264 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2264 : RowsChecked 6 2264 2272 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2272 : RowsChecked 6 2272 2280 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2280 : RowsChecked 6 2280 2288 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2288 : RowsChecked 6 2288 2296 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2296 : RowsChecked 6 2296 2304 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2304 : RowsChecked 6 2304 2312 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2312 : RowsChecked 6 2312 2320 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2320 : RowsChecked 6 2320 2328 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2328 : RowsChecked 6 2328 2336 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2336 : RowsChecked 6 2336 2344 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2344 : RowsChecked 6 2344 2352 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2352 : RowsChecked 6 2352 2360 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2360 : RowsChecked 6 2360 2368 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2368 : RowsChecked 6 2368 2376 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2376 : RowsChecked 6 2376 2384 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2384 : RowsChecked 6 2384 2392 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2392 : RowsChecked 6 2392 2400 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2400 : RowsChecked 6 2400 2408 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2408 : RowsChecked 6 2408 2416 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2416 : RowsChecked 6 2416 2424 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2424 : RowsChecked 6 2424 2432 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2432 : RowsChecked 6 2432 2440 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2440 : RowsChecked 6 2440 2448 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2448 : RowsChecked 6 2448 2456 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2456 : RowsChecked 6 2456 2464 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2464 : RowsChecked 6 2464 2472 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2472 : RowsChecked 6 2472 2480 := sharedChunk (count:=8) (by decide +kernel)

theorem batch6_2480 : RowsChecked 6 2480 2483 := sharedChunk (count:=3) (by decide +kernel)

theorem deadLayer6 : LayerDead 6 := deadSucc deadLayer5 (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin batch6_0 batch6_8) (checkedJoin batch6_16 batch6_24)) (checkedJoin (checkedJoin batch6_32 batch6_40) (checkedJoin batch6_48 (checkedJoin batch6_56 batch6_64)))) (checkedJoin (checkedJoin (checkedJoin batch6_72 batch6_80) (checkedJoin batch6_88 (checkedJoin batch6_96 batch6_104))) (checkedJoin (checkedJoin batch6_112 batch6_120) (checkedJoin batch6_128 (checkedJoin batch6_136 batch6_144))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin batch6_152 batch6_160) (checkedJoin batch6_168 batch6_176)) (checkedJoin (checkedJoin batch6_184 batch6_192) (checkedJoin batch6_200 (checkedJoin batch6_208 batch6_216)))) (checkedJoin (checkedJoin (checkedJoin batch6_224 batch6_232) (checkedJoin batch6_240 (checkedJoin batch6_248 batch6_256))) (checkedJoin (checkedJoin batch6_264 batch6_272) (checkedJoin batch6_280 (checkedJoin batch6_288 batch6_296)))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin batch6_304 batch6_312) (checkedJoin batch6_320 batch6_328)) (checkedJoin (checkedJoin batch6_336 batch6_344) (checkedJoin batch6_352 (checkedJoin batch6_360 batch6_368)))) (checkedJoin (checkedJoin (checkedJoin batch6_376 batch6_384) (checkedJoin batch6_392 (checkedJoin batch6_400 batch6_408))) (checkedJoin (checkedJoin batch6_416 batch6_424) (checkedJoin batch6_432 (checkedJoin batch6_440 batch6_448))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin batch6_456 batch6_464) (checkedJoin batch6_472 (checkedJoin batch6_480 batch6_488))) (checkedJoin (checkedJoin batch6_496 batch6_504) (checkedJoin batch6_512 (checkedJoin batch6_520 batch6_528)))) (checkedJoin (checkedJoin (checkedJoin batch6_536 batch6_544) (checkedJoin batch6_552 (checkedJoin batch6_560 batch6_568))) (checkedJoin (checkedJoin batch6_576 batch6_584) (checkedJoin batch6_592 (checkedJoin batch6_600 batch6_608))))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin batch6_616 batch6_624) (checkedJoin batch6_632 batch6_640)) (checkedJoin (checkedJoin batch6_648 batch6_656) (checkedJoin batch6_664 (checkedJoin batch6_672 batch6_680)))) (checkedJoin (checkedJoin (checkedJoin batch6_688 batch6_696) (checkedJoin batch6_704 (checkedJoin batch6_712 batch6_720))) (checkedJoin (checkedJoin batch6_728 batch6_736) (checkedJoin batch6_744 (checkedJoin batch6_752 batch6_760))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin batch6_768 batch6_776) (checkedJoin batch6_784 (checkedJoin batch6_792 batch6_800))) (checkedJoin (checkedJoin batch6_808 batch6_816) (checkedJoin batch6_824 (checkedJoin batch6_832 batch6_840)))) (checkedJoin (checkedJoin (checkedJoin batch6_848 batch6_856) (checkedJoin batch6_864 (checkedJoin batch6_872 batch6_880))) (checkedJoin (checkedJoin batch6_888 batch6_896) (checkedJoin batch6_904 (checkedJoin batch6_912 batch6_920)))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin batch6_928 batch6_936) (checkedJoin batch6_944 batch6_952)) (checkedJoin (checkedJoin batch6_960 batch6_968) (checkedJoin batch6_976 (checkedJoin batch6_984 batch6_992)))) (checkedJoin (checkedJoin (checkedJoin batch6_1000 batch6_1008) (checkedJoin batch6_1016 (checkedJoin batch6_1024 batch6_1032))) (checkedJoin (checkedJoin batch6_1040 batch6_1048) (checkedJoin batch6_1056 (checkedJoin batch6_1064 batch6_1072))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin batch6_1080 batch6_1088) (checkedJoin batch6_1096 (checkedJoin batch6_1104 batch6_1112))) (checkedJoin (checkedJoin batch6_1120 batch6_1128) (checkedJoin batch6_1136 (checkedJoin batch6_1144 batch6_1152)))) (checkedJoin (checkedJoin (checkedJoin batch6_1160 batch6_1168) (checkedJoin batch6_1176 (checkedJoin batch6_1184 batch6_1192))) (checkedJoin (checkedJoin batch6_1200 batch6_1208) (checkedJoin batch6_1216 (checkedJoin batch6_1224 batch6_1232)))))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin batch6_1240 batch6_1248) (checkedJoin batch6_1256 batch6_1264)) (checkedJoin (checkedJoin batch6_1272 batch6_1280) (checkedJoin batch6_1288 (checkedJoin batch6_1296 batch6_1304)))) (checkedJoin (checkedJoin (checkedJoin batch6_1312 batch6_1320) (checkedJoin batch6_1328 (checkedJoin batch6_1336 batch6_1344))) (checkedJoin (checkedJoin batch6_1352 batch6_1360) (checkedJoin batch6_1368 (checkedJoin batch6_1376 batch6_1384))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin batch6_1392 batch6_1400) (checkedJoin batch6_1408 (checkedJoin batch6_1416 batch6_1424))) (checkedJoin (checkedJoin batch6_1432 batch6_1440) (checkedJoin batch6_1448 (checkedJoin batch6_1456 batch6_1464)))) (checkedJoin (checkedJoin (checkedJoin batch6_1472 batch6_1480) (checkedJoin batch6_1488 (checkedJoin batch6_1496 batch6_1504))) (checkedJoin (checkedJoin batch6_1512 batch6_1520) (checkedJoin batch6_1528 (checkedJoin batch6_1536 batch6_1544)))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin batch6_1552 batch6_1560) (checkedJoin batch6_1568 batch6_1576)) (checkedJoin (checkedJoin batch6_1584 batch6_1592) (checkedJoin batch6_1600 (checkedJoin batch6_1608 batch6_1616)))) (checkedJoin (checkedJoin (checkedJoin batch6_1624 batch6_1632) (checkedJoin batch6_1640 (checkedJoin batch6_1648 batch6_1656))) (checkedJoin (checkedJoin batch6_1664 batch6_1672) (checkedJoin batch6_1680 (checkedJoin batch6_1688 batch6_1696))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin batch6_1704 batch6_1712) (checkedJoin batch6_1720 (checkedJoin batch6_1728 batch6_1736))) (checkedJoin (checkedJoin batch6_1744 batch6_1752) (checkedJoin batch6_1760 (checkedJoin batch6_1768 batch6_1776)))) (checkedJoin (checkedJoin (checkedJoin batch6_1784 batch6_1792) (checkedJoin batch6_1800 (checkedJoin batch6_1808 batch6_1816))) (checkedJoin (checkedJoin batch6_1824 batch6_1832) (checkedJoin batch6_1840 (checkedJoin batch6_1848 batch6_1856))))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin batch6_1864 batch6_1872) (checkedJoin batch6_1880 batch6_1888)) (checkedJoin (checkedJoin batch6_1896 batch6_1904) (checkedJoin batch6_1912 (checkedJoin batch6_1920 batch6_1928)))) (checkedJoin (checkedJoin (checkedJoin batch6_1936 batch6_1944) (checkedJoin batch6_1952 (checkedJoin batch6_1960 batch6_1968))) (checkedJoin (checkedJoin batch6_1976 batch6_1984) (checkedJoin batch6_1992 (checkedJoin batch6_2000 batch6_2008))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin batch6_2016 batch6_2024) (checkedJoin batch6_2032 (checkedJoin batch6_2040 batch6_2048))) (checkedJoin (checkedJoin batch6_2056 batch6_2064) (checkedJoin batch6_2072 (checkedJoin batch6_2080 batch6_2088)))) (checkedJoin (checkedJoin (checkedJoin batch6_2096 batch6_2104) (checkedJoin batch6_2112 (checkedJoin batch6_2120 batch6_2128))) (checkedJoin (checkedJoin batch6_2136 batch6_2144) (checkedJoin batch6_2152 (checkedJoin batch6_2160 batch6_2168)))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin batch6_2176 batch6_2184) (checkedJoin batch6_2192 batch6_2200)) (checkedJoin (checkedJoin batch6_2208 batch6_2216) (checkedJoin batch6_2224 (checkedJoin batch6_2232 batch6_2240)))) (checkedJoin (checkedJoin (checkedJoin batch6_2248 batch6_2256) (checkedJoin batch6_2264 (checkedJoin batch6_2272 batch6_2280))) (checkedJoin (checkedJoin batch6_2288 batch6_2296) (checkedJoin batch6_2304 (checkedJoin batch6_2312 batch6_2320))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin batch6_2328 batch6_2336) (checkedJoin batch6_2344 (checkedJoin batch6_2352 batch6_2360))) (checkedJoin (checkedJoin batch6_2368 batch6_2376) (checkedJoin batch6_2384 (checkedJoin batch6_2392 batch6_2400)))) (checkedJoin (checkedJoin (checkedJoin batch6_2408 batch6_2416) (checkedJoin batch6_2424 (checkedJoin batch6_2432 batch6_2440))) (checkedJoin (checkedJoin batch6_2448 batch6_2456) (checkedJoin batch6_2464 (checkedJoin batch6_2472 batch6_2480)))))))))

theorem batch7_0 : RowsChecked 7 0 8 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_8 : RowsChecked 7 8 16 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_16 : RowsChecked 7 16 24 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_24 : RowsChecked 7 24 32 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_32 : RowsChecked 7 32 40 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_40 : RowsChecked 7 40 48 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_48 : RowsChecked 7 48 56 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_56 : RowsChecked 7 56 64 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_64 : RowsChecked 7 64 72 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_72 : RowsChecked 7 72 80 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_80 : RowsChecked 7 80 88 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_88 : RowsChecked 7 88 96 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_96 : RowsChecked 7 96 104 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_104 : RowsChecked 7 104 112 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_112 : RowsChecked 7 112 120 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_120 : RowsChecked 7 120 128 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_128 : RowsChecked 7 128 136 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_136 : RowsChecked 7 136 144 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_144 : RowsChecked 7 144 152 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_152 : RowsChecked 7 152 160 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_160 : RowsChecked 7 160 168 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_168 : RowsChecked 7 168 176 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_176 : RowsChecked 7 176 184 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_184 : RowsChecked 7 184 192 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_192 : RowsChecked 7 192 200 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_200 : RowsChecked 7 200 208 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_208 : RowsChecked 7 208 216 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_216 : RowsChecked 7 216 224 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_224 : RowsChecked 7 224 232 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_232 : RowsChecked 7 232 240 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_240 : RowsChecked 7 240 248 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_248 : RowsChecked 7 248 256 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_256 : RowsChecked 7 256 264 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_264 : RowsChecked 7 264 272 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_272 : RowsChecked 7 272 280 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_280 : RowsChecked 7 280 288 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_288 : RowsChecked 7 288 296 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_296 : RowsChecked 7 296 304 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_304 : RowsChecked 7 304 312 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_312 : RowsChecked 7 312 320 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_320 : RowsChecked 7 320 328 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_328 : RowsChecked 7 328 336 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_336 : RowsChecked 7 336 344 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_344 : RowsChecked 7 344 352 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_352 : RowsChecked 7 352 360 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_360 : RowsChecked 7 360 368 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_368 : RowsChecked 7 368 376 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_376 : RowsChecked 7 376 384 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_384 : RowsChecked 7 384 392 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_392 : RowsChecked 7 392 400 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_400 : RowsChecked 7 400 408 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_408 : RowsChecked 7 408 416 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_416 : RowsChecked 7 416 424 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_424 : RowsChecked 7 424 432 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_432 : RowsChecked 7 432 440 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_440 : RowsChecked 7 440 448 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_448 : RowsChecked 7 448 456 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_456 : RowsChecked 7 456 464 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_464 : RowsChecked 7 464 472 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_472 : RowsChecked 7 472 480 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_480 : RowsChecked 7 480 488 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_488 : RowsChecked 7 488 496 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_496 : RowsChecked 7 496 504 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_504 : RowsChecked 7 504 512 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_512 : RowsChecked 7 512 520 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_520 : RowsChecked 7 520 528 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_528 : RowsChecked 7 528 536 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_536 : RowsChecked 7 536 544 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_544 : RowsChecked 7 544 552 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_552 : RowsChecked 7 552 560 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_560 : RowsChecked 7 560 568 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_568 : RowsChecked 7 568 576 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_576 : RowsChecked 7 576 584 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_584 : RowsChecked 7 584 592 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_592 : RowsChecked 7 592 600 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_600 : RowsChecked 7 600 608 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_608 : RowsChecked 7 608 616 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_616 : RowsChecked 7 616 624 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_624 : RowsChecked 7 624 632 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_632 : RowsChecked 7 632 640 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_640 : RowsChecked 7 640 648 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_648 : RowsChecked 7 648 656 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_656 : RowsChecked 7 656 664 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_664 : RowsChecked 7 664 672 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_672 : RowsChecked 7 672 680 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_680 : RowsChecked 7 680 688 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_688 : RowsChecked 7 688 696 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_696 : RowsChecked 7 696 704 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_704 : RowsChecked 7 704 712 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_712 : RowsChecked 7 712 720 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_720 : RowsChecked 7 720 728 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_728 : RowsChecked 7 728 736 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_736 : RowsChecked 7 736 744 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_744 : RowsChecked 7 744 752 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_752 : RowsChecked 7 752 760 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_760 : RowsChecked 7 760 768 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_768 : RowsChecked 7 768 776 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_776 : RowsChecked 7 776 784 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_784 : RowsChecked 7 784 792 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_792 : RowsChecked 7 792 800 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_800 : RowsChecked 7 800 808 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_808 : RowsChecked 7 808 816 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_816 : RowsChecked 7 816 824 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_824 : RowsChecked 7 824 832 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_832 : RowsChecked 7 832 840 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_840 : RowsChecked 7 840 848 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_848 : RowsChecked 7 848 856 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_856 : RowsChecked 7 856 864 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_864 : RowsChecked 7 864 872 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_872 : RowsChecked 7 872 880 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_880 : RowsChecked 7 880 888 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_888 : RowsChecked 7 888 896 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_896 : RowsChecked 7 896 904 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_904 : RowsChecked 7 904 912 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_912 : RowsChecked 7 912 920 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_920 : RowsChecked 7 920 928 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_928 : RowsChecked 7 928 936 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_936 : RowsChecked 7 936 944 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_944 : RowsChecked 7 944 952 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_952 : RowsChecked 7 952 960 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_960 : RowsChecked 7 960 968 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_968 : RowsChecked 7 968 976 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_976 : RowsChecked 7 976 984 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_984 : RowsChecked 7 984 992 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_992 : RowsChecked 7 992 1000 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1000 : RowsChecked 7 1000 1008 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1008 : RowsChecked 7 1008 1016 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1016 : RowsChecked 7 1016 1024 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1024 : RowsChecked 7 1024 1032 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1032 : RowsChecked 7 1032 1040 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1040 : RowsChecked 7 1040 1048 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1048 : RowsChecked 7 1048 1056 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1056 : RowsChecked 7 1056 1064 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1064 : RowsChecked 7 1064 1072 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1072 : RowsChecked 7 1072 1080 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1080 : RowsChecked 7 1080 1088 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1088 : RowsChecked 7 1088 1096 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1096 : RowsChecked 7 1096 1104 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1104 : RowsChecked 7 1104 1112 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1112 : RowsChecked 7 1112 1120 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1120 : RowsChecked 7 1120 1128 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1128 : RowsChecked 7 1128 1136 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1136 : RowsChecked 7 1136 1144 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1144 : RowsChecked 7 1144 1152 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1152 : RowsChecked 7 1152 1160 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1160 : RowsChecked 7 1160 1168 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1168 : RowsChecked 7 1168 1176 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1176 : RowsChecked 7 1176 1184 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1184 : RowsChecked 7 1184 1192 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1192 : RowsChecked 7 1192 1200 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1200 : RowsChecked 7 1200 1208 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1208 : RowsChecked 7 1208 1216 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1216 : RowsChecked 7 1216 1224 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1224 : RowsChecked 7 1224 1232 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1232 : RowsChecked 7 1232 1240 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1240 : RowsChecked 7 1240 1248 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1248 : RowsChecked 7 1248 1256 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1256 : RowsChecked 7 1256 1264 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1264 : RowsChecked 7 1264 1272 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1272 : RowsChecked 7 1272 1280 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1280 : RowsChecked 7 1280 1288 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1288 : RowsChecked 7 1288 1296 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1296 : RowsChecked 7 1296 1304 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1304 : RowsChecked 7 1304 1312 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1312 : RowsChecked 7 1312 1320 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1320 : RowsChecked 7 1320 1328 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1328 : RowsChecked 7 1328 1336 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1336 : RowsChecked 7 1336 1344 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1344 : RowsChecked 7 1344 1352 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1352 : RowsChecked 7 1352 1360 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1360 : RowsChecked 7 1360 1368 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1368 : RowsChecked 7 1368 1376 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1376 : RowsChecked 7 1376 1384 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1384 : RowsChecked 7 1384 1392 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1392 : RowsChecked 7 1392 1400 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1400 : RowsChecked 7 1400 1408 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1408 : RowsChecked 7 1408 1416 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1416 : RowsChecked 7 1416 1424 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1424 : RowsChecked 7 1424 1432 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1432 : RowsChecked 7 1432 1440 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1440 : RowsChecked 7 1440 1448 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1448 : RowsChecked 7 1448 1456 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1456 : RowsChecked 7 1456 1464 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1464 : RowsChecked 7 1464 1472 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1472 : RowsChecked 7 1472 1480 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1480 : RowsChecked 7 1480 1488 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1488 : RowsChecked 7 1488 1496 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1496 : RowsChecked 7 1496 1504 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1504 : RowsChecked 7 1504 1512 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1512 : RowsChecked 7 1512 1520 := sharedChunk (count:=8) (by decide +kernel)

theorem batch7_1520 : RowsChecked 7 1520 1523 := sharedChunk (count:=3) (by decide +kernel)

theorem deadLayer7 : LayerDead 7 := deadSucc deadLayer6 (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin batch7_0 batch7_8) (checkedJoin batch7_16 (checkedJoin batch7_24 batch7_32))) (checkedJoin (checkedJoin batch7_40 (checkedJoin batch7_48 batch7_56)) (checkedJoin batch7_64 (checkedJoin batch7_72 batch7_80)))) (checkedJoin (checkedJoin (checkedJoin batch7_88 (checkedJoin batch7_96 batch7_104)) (checkedJoin batch7_112 (checkedJoin batch7_120 batch7_128))) (checkedJoin (checkedJoin batch7_136 (checkedJoin batch7_144 batch7_152)) (checkedJoin batch7_160 (checkedJoin batch7_168 batch7_176))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin batch7_184 (checkedJoin batch7_192 batch7_200)) (checkedJoin batch7_208 (checkedJoin batch7_216 batch7_224))) (checkedJoin (checkedJoin batch7_232 (checkedJoin batch7_240 batch7_248)) (checkedJoin batch7_256 (checkedJoin batch7_264 batch7_272)))) (checkedJoin (checkedJoin (checkedJoin batch7_280 (checkedJoin batch7_288 batch7_296)) (checkedJoin batch7_304 (checkedJoin batch7_312 batch7_320))) (checkedJoin (checkedJoin batch7_328 (checkedJoin batch7_336 batch7_344)) (checkedJoin batch7_352 (checkedJoin batch7_360 batch7_368)))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin batch7_376 (checkedJoin batch7_384 batch7_392)) (checkedJoin batch7_400 (checkedJoin batch7_408 batch7_416))) (checkedJoin (checkedJoin batch7_424 (checkedJoin batch7_432 batch7_440)) (checkedJoin batch7_448 (checkedJoin batch7_456 batch7_464)))) (checkedJoin (checkedJoin (checkedJoin batch7_472 (checkedJoin batch7_480 batch7_488)) (checkedJoin batch7_496 (checkedJoin batch7_504 batch7_512))) (checkedJoin (checkedJoin batch7_520 (checkedJoin batch7_528 batch7_536)) (checkedJoin batch7_544 (checkedJoin batch7_552 batch7_560))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin batch7_568 (checkedJoin batch7_576 batch7_584)) (checkedJoin batch7_592 (checkedJoin batch7_600 batch7_608))) (checkedJoin (checkedJoin batch7_616 (checkedJoin batch7_624 batch7_632)) (checkedJoin batch7_640 (checkedJoin batch7_648 batch7_656)))) (checkedJoin (checkedJoin (checkedJoin batch7_664 (checkedJoin batch7_672 batch7_680)) (checkedJoin batch7_688 (checkedJoin batch7_696 batch7_704))) (checkedJoin (checkedJoin batch7_712 (checkedJoin batch7_720 batch7_728)) (checkedJoin batch7_736 (checkedJoin batch7_744 batch7_752))))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin batch7_760 (checkedJoin batch7_768 batch7_776)) (checkedJoin batch7_784 (checkedJoin batch7_792 batch7_800))) (checkedJoin (checkedJoin batch7_808 (checkedJoin batch7_816 batch7_824)) (checkedJoin batch7_832 (checkedJoin batch7_840 batch7_848)))) (checkedJoin (checkedJoin (checkedJoin batch7_856 (checkedJoin batch7_864 batch7_872)) (checkedJoin batch7_880 (checkedJoin batch7_888 batch7_896))) (checkedJoin (checkedJoin batch7_904 (checkedJoin batch7_912 batch7_920)) (checkedJoin batch7_928 (checkedJoin batch7_936 batch7_944))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin batch7_952 (checkedJoin batch7_960 batch7_968)) (checkedJoin batch7_976 (checkedJoin batch7_984 batch7_992))) (checkedJoin (checkedJoin batch7_1000 (checkedJoin batch7_1008 batch7_1016)) (checkedJoin batch7_1024 (checkedJoin batch7_1032 batch7_1040)))) (checkedJoin (checkedJoin (checkedJoin batch7_1048 (checkedJoin batch7_1056 batch7_1064)) (checkedJoin batch7_1072 (checkedJoin batch7_1080 batch7_1088))) (checkedJoin (checkedJoin batch7_1096 (checkedJoin batch7_1104 batch7_1112)) (checkedJoin batch7_1120 (checkedJoin batch7_1128 batch7_1136)))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin batch7_1144 (checkedJoin batch7_1152 batch7_1160)) (checkedJoin batch7_1168 (checkedJoin batch7_1176 batch7_1184))) (checkedJoin (checkedJoin batch7_1192 (checkedJoin batch7_1200 batch7_1208)) (checkedJoin batch7_1216 (checkedJoin batch7_1224 batch7_1232)))) (checkedJoin (checkedJoin (checkedJoin batch7_1240 (checkedJoin batch7_1248 batch7_1256)) (checkedJoin batch7_1264 (checkedJoin batch7_1272 batch7_1280))) (checkedJoin (checkedJoin batch7_1288 (checkedJoin batch7_1296 batch7_1304)) (checkedJoin batch7_1312 (checkedJoin batch7_1320 batch7_1328))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin batch7_1336 (checkedJoin batch7_1344 batch7_1352)) (checkedJoin batch7_1360 (checkedJoin batch7_1368 batch7_1376))) (checkedJoin (checkedJoin batch7_1384 (checkedJoin batch7_1392 batch7_1400)) (checkedJoin batch7_1408 (checkedJoin batch7_1416 batch7_1424)))) (checkedJoin (checkedJoin (checkedJoin batch7_1432 (checkedJoin batch7_1440 batch7_1448)) (checkedJoin batch7_1456 (checkedJoin batch7_1464 batch7_1472))) (checkedJoin (checkedJoin batch7_1480 (checkedJoin batch7_1488 batch7_1496)) (checkedJoin batch7_1504 (checkedJoin batch7_1512 batch7_1520))))))))

theorem batch8_0 : RowsChecked 8 0 8 := sharedChunk (count:=8) (by decide +kernel)

theorem batch8_8 : RowsChecked 8 8 16 := sharedChunk (count:=8) (by decide +kernel)

theorem batch8_16 : RowsChecked 8 16 24 := sharedChunk (count:=8) (by decide +kernel)

theorem batch8_24 : RowsChecked 8 24 32 := sharedChunk (count:=8) (by decide +kernel)

theorem batch8_32 : RowsChecked 8 32 40 := sharedChunk (count:=8) (by decide +kernel)

theorem batch8_40 : RowsChecked 8 40 48 := sharedChunk (count:=8) (by decide +kernel)

theorem batch8_48 : RowsChecked 8 48 56 := sharedChunk (count:=8) (by decide +kernel)

theorem batch8_56 : RowsChecked 8 56 64 := sharedChunk (count:=8) (by decide +kernel)

theorem batch8_64 : RowsChecked 8 64 72 := sharedChunk (count:=8) (by decide +kernel)

theorem batch8_72 : RowsChecked 8 72 80 := sharedChunk (count:=8) (by decide +kernel)

theorem batch8_80 : RowsChecked 8 80 88 := sharedChunk (count:=8) (by decide +kernel)

theorem batch8_88 : RowsChecked 8 88 96 := sharedChunk (count:=8) (by decide +kernel)

theorem batch8_96 : RowsChecked 8 96 104 := sharedChunk (count:=8) (by decide +kernel)

theorem batch8_104 : RowsChecked 8 104 112 := sharedChunk (count:=8) (by decide +kernel)

theorem batch8_112 : RowsChecked 8 112 120 := sharedChunk (count:=8) (by decide +kernel)

theorem batch8_120 : RowsChecked 8 120 128 := sharedChunk (count:=8) (by decide +kernel)

theorem batch8_128 : RowsChecked 8 128 136 := sharedChunk (count:=8) (by decide +kernel)

theorem batch8_136 : RowsChecked 8 136 144 := sharedChunk (count:=8) (by decide +kernel)

theorem batch8_144 : RowsChecked 8 144 152 := sharedChunk (count:=8) (by decide +kernel)

theorem batch8_152 : RowsChecked 8 152 160 := sharedChunk (count:=8) (by decide +kernel)

theorem batch8_160 : RowsChecked 8 160 168 := sharedChunk (count:=8) (by decide +kernel)

theorem batch8_168 : RowsChecked 8 168 176 := sharedChunk (count:=8) (by decide +kernel)

theorem batch8_176 : RowsChecked 8 176 184 := sharedChunk (count:=8) (by decide +kernel)

theorem batch8_184 : RowsChecked 8 184 192 := sharedChunk (count:=8) (by decide +kernel)

theorem batch8_192 : RowsChecked 8 192 200 := sharedChunk (count:=8) (by decide +kernel)

theorem batch8_200 : RowsChecked 8 200 208 := sharedChunk (count:=8) (by decide +kernel)

theorem batch8_208 : RowsChecked 8 208 216 := sharedChunk (count:=8) (by decide +kernel)

theorem batch8_216 : RowsChecked 8 216 224 := sharedChunk (count:=8) (by decide +kernel)

theorem batch8_224 : RowsChecked 8 224 232 := sharedChunk (count:=8) (by decide +kernel)

theorem batch8_232 : RowsChecked 8 232 240 := sharedChunk (count:=8) (by decide +kernel)

theorem batch8_240 : RowsChecked 8 240 244 := sharedChunk (count:=4) (by decide +kernel)

theorem deadLayer8 : LayerDead 8 := deadSucc deadLayer7 (checkedJoin (checkedJoin (checkedJoin (checkedJoin batch8_0 (checkedJoin batch8_8 batch8_16)) (checkedJoin (checkedJoin batch8_24 batch8_32) (checkedJoin batch8_40 batch8_48))) (checkedJoin (checkedJoin (checkedJoin batch8_56 batch8_64) (checkedJoin batch8_72 batch8_80)) (checkedJoin (checkedJoin batch8_88 batch8_96) (checkedJoin batch8_104 batch8_112)))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin batch8_120 batch8_128) (checkedJoin batch8_136 batch8_144)) (checkedJoin (checkedJoin batch8_152 batch8_160) (checkedJoin batch8_168 batch8_176))) (checkedJoin (checkedJoin (checkedJoin batch8_184 batch8_192) (checkedJoin batch8_200 batch8_208)) (checkedJoin (checkedJoin batch8_216 batch8_224) (checkedJoin batch8_232 batch8_240)))))

theorem batch9_0 : RowsChecked 9 0 8 := sharedChunk (count:=8) (by decide +kernel)

theorem batch9_8 : RowsChecked 9 8 15 := sharedChunk (count:=7) (by decide +kernel)

theorem deadLayer9 : LayerDead 9 := deadSucc deadLayer8 (checkedJoin batch9_0 batch9_8)

theorem batch10_0 : RowsChecked 10 0 1 := sharedChunk (count:=1) (by decide +kernel)

theorem deadLayer10 : LayerDead 10 := deadSucc deadLayer9 batch10_0

theorem excluded : ¬ Live 10 base := initialExclusion deadLayer10 (by decide +kernel) (by decide +kernel)

end PEqualNP.Outside.L_clb_146.Residual

theorem PEqualNP.Outside.L_clb_146 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 12 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (311 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((311 : ℕ).testBit (4 * u.val + v.val))) { C with output := j }) :=
  PEqualNP.Outside.L_clb_146.posted_of_residual PEqualNP.Outside.L_clb_146.Residual.excluded
