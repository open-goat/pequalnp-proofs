import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29516

def baseList : List (List ℕ) :=
  [[1, 9], [2, 11], [3, 4], [4, 5], [5, 13], [6, 14], [7, 15], [8, 16], [0, 1],
   [1, 10], [1, 2], [2, 12], [2, 3], [5, 6], [6, 7], [7, 8], [8, 17], [0, 8]]

def baseAdj : Nat :=
  0x1010002010000000180000000c0000000600000000c000010040000000600000402000000030001010000008080000040400000202000000030000000180000080400000202

inductive Cert where
  | skip
  | leaf (mA mB : Nat)
  | split (v : Nat) (cs : List Cert)

def closed (adj mask : Nat) : Nat → Bool
  | 0 => true
  | u + 1 =>
    (match Nat.beq ((mask >>> u) &&& 1) 0 with
     | true => true
     | false => !(Nat.beq ((adj >>> (u <<< 5)) &&& mask) 0)) && closed adj mask u

def checkLeaf (adj mA mB : Nat) : Bool :=
  Nat.beq (mA &&& mB) 0 &&
  Nat.blt mA 262144 && Nat.blt mB 262144 &&
  Nat.beq ((mA >>> 3) &&& 1) 1 && Nat.beq ((mB >>> 13) &&& 1) 1 &&
  closed adj mA 18 && closed adj mB 18

mutual
  def verify (adj : Nat) : Cert → Bool
    | Cert.skip => false
    | Cert.leaf mA mB => checkLeaf adj mA mB
    | Cert.split v cs => Nat.blt v 18 && verifyList adj v 0 cs

  def verifyList (adj v w : Nat) : List Cert → Bool
    | [] => Nat.beq w 18
    | c :: rest =>
      (match c with
       | Cert.skip => Nat.beq w v || Nat.beq ((baseAdj >>> ((v <<< 5) + w)) &&& 1) 1
       | Cert.leaf mA mB => checkLeaf (adj ||| (1 <<< ((v <<< 5) + w))) mA mB
       | Cert.split v' cs' => verify (adj ||| (1 <<< ((v <<< 5) + w))) (Cert.split v' cs')) &&
      verifyList adj v (w + 1) rest
end

def baseCheck : Bool :=
  (List.range 18).all fun u =>
    Nat.ble (baseList.getD u []).length 2 &&
    (List.range 18).all fun w =>
      !(Nat.beq ((baseAdj >>> ((u <<< 5) + w)) &&& 1) 1) || (baseList.getD u []).contains w

def AdjOk (M : List (List ℕ)) (adj : Nat) : Prop :=
  ∀ u w : ℕ, u < 18 → w < 18 → adj.testBit ((u <<< 5) + w) = true → w ∈ M.getD u []

noncomputable def mkWalk (M : List (List ℕ)) (mask : Nat)
    (hstep : ∀ u : ℕ, u < 18 → mask.testBit u = true →
      ∃ w : ℕ, w < 18 ∧ mask.testBit w = true ∧ w ∈ M.getD u [])
    (s : Nat) (hs : s < 18 ∧ mask.testBit s = true) :
    ℕ → { u : ℕ // u < 18 ∧ mask.testBit u = true }
  | 0 => ⟨s, hs⟩
  | i + 1 =>
    let cur := mkWalk M mask hstep s hs i
    ⟨Classical.choose (hstep cur.1 cur.2.1 cur.2.2),
      (Classical.choose_spec (hstep cur.1 cur.2.1 cur.2.2)).1,
      (Classical.choose_spec (hstep cur.1 cur.2.1 cur.2.2)).2.1⟩

def cert : Cert :=
  .split 14 [
    .split 17 [.skip, .leaf 219306 42837, .leaf 22571 239316, .leaf 213160 48983, .leaf 16431 237776, .leaf 213160 48983, .leaf 16447 237760, .leaf 16447 237760, .skip, .leaf 22571 239316, .leaf 22571 239316, .leaf 219304 42839, .leaf 217256 44887, .leaf 16447 237760, .leaf 213160 48983, .leaf 16447 237760, .leaf 16447 237760, .skip],
    .leaf 22570 239573,
    .split 10 [.leaf 16444 239553, .skip, .skip, .leaf 214697 47446, .leaf 16428 239569, .leaf 214697 47446, .leaf 16444 239553, .leaf 16444 239553, .leaf 16444 239553, .leaf 16444 239553, .skip, .leaf 220841 41302, .leaf 218793 43350, .leaf 16444 239553, .leaf 214697 47446, .leaf 16444 239553, .leaf 16444 239553, .leaf 16444 239553],
    .leaf 16424 245719,
    .split 10 [
      .leaf 16440 239553,
      .skip,
      .skip,
      .leaf 214697 47446,
      .split 2 [
        .leaf 16440 245703,
        .leaf 16440 245703,
        .skip,
        .skip,
        .skip,
        .split 4 [
          .leaf 1561 260582,
          .leaf 6170 255973,
          .split 12 [.leaf 28 262115, .leaf 28 262115, .skip, .skip, .leaf 214701 47442, .leaf 28 262115, .leaf 28 262115, .leaf 28 262115, .leaf 28 262115, .leaf 28 262115, .leaf 28 262115, .leaf 28 262115, .skip, .leaf 28 262115, .leaf 28 262115, .leaf 28 262115, .leaf 28 262115, .leaf 28 262115],
          .leaf 24 262119,
          .skip,
          .skip,
          .leaf 39258 222885,
          .leaf 198297 63846,
          .leaf 6426 255717,
          .leaf 1560 260583,
          .leaf 1048 261095,
          .leaf 6168 255975,
          .leaf 4120 258023,
          .skip,
          .leaf 16408 245735,
          .leaf 39194 222949,
          .leaf 198169 63974,
          .leaf 132633 129510
        ],
        .leaf 16440 245703,
        .leaf 16440 245703,
        .leaf 16440 245703,
        .leaf 16440 245703,
        .leaf 16440 245703,
        .leaf 16440 245703,
        .leaf 16440 245703,
        .leaf 16440 245703,
        .split 5 [
          .leaf 1593 260550,
          .leaf 6202 255941,
          .leaf 44 255953,
          .leaf 56 262087,
          .leaf 56 262087,
          .skip,
          .skip,
          .leaf 198329 63814,
          .leaf 6458 255685,
          .leaf 1592 260551,
          .leaf 1080 261063,
          .leaf 6200 255943,
          .leaf 4152 257991,
          .split 4 [.leaf 31 8224, .leaf 30 8224, .leaf 28 8224, .leaf 24 262119, .skip, .skip, .leaf 479 8224, .leaf 415 8224, .leaf 287 8224, .leaf 542 8224, .leaf 1048 261095, .leaf 2076 8224, .leaf 4120 258023, .skip, .leaf 16408 8224, .leaf 33183 8224, .leaf 65823 8224, .leaf 131103 8224],
          .skip,
          .leaf 39226 222917,
          .leaf 198201 63942,
          .leaf 132665 129478
        ],
        .leaf 16440 245703,
        .leaf 16440 245703,
        .leaf 16440 245703
      ],
      .leaf 214697 47446,
      .leaf 16440 239553,
      .leaf 16440 239553,
      .leaf 16440 239553,
      .leaf 16440 239553,
      .skip,
      .leaf 220841 41302,
      .leaf 218793 43350,
      .leaf 16440 239553,
      .leaf 214697 47446,
      .leaf 16440 239553,
      .leaf 16440 239553,
      .leaf 16440 239553
    ],
    .leaf 16424 245719,
    .skip,
    .skip,
    .leaf 22826 239317,
    .split 0 [.skip, .skip, .leaf 23082 239061, .leaf 213161 48982, .leaf 16942 238033, .leaf 213161 48982, .leaf 16958 238017, .leaf 16958 238017, .leaf 16958 238017, .skip, .leaf 23082 239061, .leaf 219305 42838, .leaf 217257 44886, .leaf 16958 238017, .leaf 213161 48982, .leaf 16958 238017, .leaf 16958 238017, .leaf 16958 238017],
    .split 9 [.leaf 17470 238529, .skip, .leaf 23594 238549, .leaf 213673 48470, .leaf 17454 238545, .leaf 213673 48470, .leaf 17470 238529, .leaf 17470 238529, .leaf 17470 238529, .skip, .skip, .leaf 219817 42326, .leaf 217769 44374, .leaf 17470 238529, .leaf 213673 48470, .leaf 17470 238529, .leaf 17470 238529, .leaf 17470 238529],
    .leaf 22568 239575,
    .leaf 20520 241623,
    .split 4 [
      .leaf 31 24608,
      .leaf 30 24608,
      .leaf 28 24608,
      .leaf 24 24608,
      .skip,
      .skip,
      .leaf 479 24608,
      .leaf 415 24608,
      .leaf 287 24608,
      .leaf 542 24608,
      .leaf 1054 24608,
      .leaf 2076 24608,
      .leaf 4120 24608,
      .skip,
      .split 3 [
        .leaf 15 24624,
        .leaf 14 24624,
        .leaf 12 24624,
        .skip,
        .skip,
        .skip,
        .leaf 463 24624,
        .leaf 399 24624,
        .leaf 271 24624,
        .leaf 526 24624,
        .leaf 1038 24624,
        .leaf 2060 24624,
        .leaf 4104 258039,
        .split 15 [
          .leaf 22954 239189,
          .split 8 [.skip, .skip, .leaf 219307 42836, .leaf 16808 245335, .leaf 213167 41296, .leaf 213151 41312, .leaf 213183 41280, .leaf 16808 245335, .skip, .leaf 219307 42836, .leaf 219307 42836, .leaf 22952 239191, .leaf 20904 241239, .leaf 213183 41280, .leaf 16808 245335, .leaf 213183 41280, .leaf 82344 179799, .leaf 147880 48727],
          .leaf 22955 42580,
          .split 13 [
            .leaf 6634 222741,
            .leaf 32872 229271,
            .leaf 6635 26132,
            .split 12 [
              .split 5 [.leaf 49240 212899, .leaf 49240 212899, .leaf 60 262083, .leaf 56 262083, .leaf 56 262083, .skip, .skip, .leaf 49240 212899, .leaf 49240 212899, .leaf 1596 260547, .leaf 1084 261059, .leaf 49240 212899, .leaf 49240 212899, .leaf 16863 8224, .skip, .leaf 32824 229315, .leaf 49240 212899, .leaf 49240 212899],
              .leaf 214717 47426,
              .skip,
              .skip,
              .leaf 214701 47442,
              .leaf 214685 47458,
              .leaf 214717 47426,
              .split 5 [.leaf 1597 260546, .leaf 49240 212899, .leaf 60 262083, .leaf 56 262083, .leaf 56 262083, .skip, .skip, .leaf 49240 212899, .leaf 49240 212899, .leaf 1596 260547, .leaf 1084 261059, .leaf 49240 212899, .leaf 49240 212899, .leaf 16863 8224, .skip, .leaf 32824 229315, .leaf 198205 63938, .leaf 132669 129474],
              .leaf 214717 47426,
              .split 5 [.leaf 49240 212899, .leaf 49240 212899, .leaf 60 262083, .leaf 56 262083, .leaf 56 262083, .skip, .skip, .leaf 49240 212899, .leaf 49240 212899, .leaf 49240 212899, .leaf 1084 261059, .leaf 49240 212899, .leaf 49240 212899, .leaf 16863 8224, .skip, .leaf 32824 229315, .leaf 49240 212899, .leaf 49240 212899],
              .split 5 [.leaf 49240 212899, .leaf 49240 212899, .leaf 60 262083, .leaf 56 262083, .leaf 56 262083, .skip, .skip, .leaf 49240 212899, .leaf 49240 212899, .leaf 49240 212899, .leaf 49240 212899, .leaf 49240 212899, .leaf 49240 212899, .leaf 16863 8224, .skip, .leaf 32824 229315, .leaf 49240 212899, .leaf 49240 212899],
              .leaf 214717 47426,
              .skip,
              .leaf 214717 47426,
              .split 5 [.leaf 1597 260546, .leaf 6186 255957, .leaf 60 262083, .leaf 56 262083, .leaf 56 262083, .skip, .skip, .leaf 198333 63810, .leaf 6442 255701, .leaf 1596 260547, .leaf 1084 261059, .leaf 6184 255959, .leaf 4136 258007, .leaf 16863 8224, .skip, .leaf 32824 229315, .leaf 198205 63938, .leaf 132669 129474],
              .leaf 214717 47426,
              .split 5 [.leaf 1597 260546, .leaf 49240 212899, .leaf 60 262083, .leaf 56 262083, .leaf 56 262083, .skip, .skip, .leaf 49240 212899, .leaf 49240 212899, .leaf 1596 260547, .leaf 1084 261059, .leaf 49240 212899, .leaf 49240 212899, .leaf 16863 8224, .skip, .leaf 32824 229315, .leaf 49240 212899, .leaf 132669 129474],
              .split 5 [.leaf 1597 260546, .leaf 49240 212899, .leaf 60 262083, .leaf 56 262083, .leaf 56 262083, .skip, .skip, .leaf 49240 212899, .leaf 49240 212899, .leaf 1596 260547, .leaf 1084 261059, .leaf 49240 212899, .leaf 49240 212899, .leaf 16863 8224, .skip, .leaf 32824 229315, .leaf 49240 212899, .leaf 49240 212899]
            ],
            .leaf 495 24592,
            .skip,
            .skip,
            .leaf 32872 229271,
            .leaf 32872 229271,
            .leaf 6635 26132,
            .leaf 6635 26132,
            .leaf 32872 229271,
            .leaf 32872 229271,
            .skip,
            .leaf 511 24576,
            .split 6 [.leaf 22954 206421, .leaf 6250 255893, .leaf 22955 9812, .leaf 104 262039, .leaf 16815 8272, .leaf 16799 8288, .skip, .skip, .leaf 6506 255637, .leaf 22955 9812, .leaf 22955 9812, .leaf 6248 255895, .leaf 4200 257943, .leaf 16831 8256, .leaf 16488 245655, .skip, .leaf 22954 206421, .leaf 22954 206421],
            .leaf 6634 222741,
            .leaf 6634 222741
          ],
          .leaf 16815 41040,
          .leaf 16799 41056,
          .leaf 16831 41024,
          .skip,
          .skip,
          .leaf 22955 42580,
          .leaf 22955 42580,
          .split 1 [.leaf 16811 48724, .skip, .skip, .leaf 16811 48724, .leaf 214701 41298, .leaf 214685 41314, .leaf 214717 41282, .leaf 16811 48724, .leaf 214717 41282, .leaf 17323 48212, .leaf 17835 47188, .skip, .leaf 20907 44628, .leaf 214717 41282, .leaf 16811 48724, .leaf 214717 41282, .leaf 82347 48724, .leaf 147883 48724],
          .split 11 [.leaf 18859 46676, .leaf 214717 43330, .skip, .leaf 18859 46676, .leaf 214701 43346, .leaf 214685 43362, .leaf 214717 43330, .leaf 18859 46676, .leaf 214717 43330, .leaf 19371 46164, .leaf 19883 45140, .skip, .skip, .leaf 214717 43330, .leaf 18859 46676, .leaf 214717 43330, .leaf 84395 46676, .leaf 149931 46676],
          .leaf 16831 41024,
          .split 5 [.leaf 63 57408, .leaf 62 57408, .leaf 60 57408, .leaf 56 57408, .leaf 56 57408, .skip, .skip, .leaf 447 57408, .leaf 319 57408, .leaf 574 57408, .leaf 1086 57408, .leaf 2108 57408, .leaf 4152 57408, .leaf 16863 8224, .skip, .leaf 39210 222933, .leaf 65855 57408, .leaf 131135 57408],
          .skip,
          .leaf 22954 239189,
          .leaf 22954 239189
        ],
        .split 5 [.leaf 22986 206389, .leaf 6186 255957, .leaf 22987 9780, .leaf 40 262103, .leaf 16847 8240, .skip, .skip, .leaf 55626 206517, .leaf 6442 255701, .leaf 22987 9780, .leaf 22987 9780, .leaf 6184 255959, .leaf 4136 258007, .leaf 16863 8224, .skip, .leaf 39210 222933, .leaf 22986 206389, .leaf 22986 206389],
        .leaf 33167 24624,
        .leaf 65807 24624,
        .leaf 131087 24624
      ],
      .leaf 33183 24608,
      .leaf 65823 24608,
      .leaf 131103 24608
    ],
    .skip,
    .leaf 55594 206549,
    .split 7 [.leaf 88362 173781, .leaf 22698 239445, .leaf 88363 42708, .leaf 16552 245591, .leaf 82223 41168, .leaf 16552 245591, .leaf 82239 41152, .skip, .skip, .leaf 88363 42708, .leaf 88363 42708, .leaf 22696 239447, .leaf 20648 241495, .leaf 82239 41152, .leaf 16552 245591, .leaf 82239 41152, .skip, .leaf 88362 173781],
    .split 16 [.leaf 153898 108245, .leaf 88234 173909, .leaf 153643 108244, .leaf 82088 180055, .leaf 147503 106704, .leaf 82088 180055, .leaf 147519 106688, .leaf 147519 106688, .skip, .leaf 153643 108244, .leaf 153643 108244, .leaf 88232 173911, .leaf 86184 175959, .leaf 147519 106688, .leaf 82088 180055, .leaf 147519 106688, .skip, .skip]
  ]

theorem baseCheck_ok : baseCheck = true := by decide +kernel

theorem cert_ok : verify baseAdj cert = true := by decide +kernel

theorem nat_beq_iff (a b : Nat) : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

theorem nat_beq_false_iff (a b : Nat) : Nat.beq a b = false ↔ a ≠ b :=
  ⟨Nat.ne_of_beq_eq_false, fun h => by
    cases hb : Nat.beq a b
    · rfl
    · exact (h (Nat.eq_of_beq_eq_true hb)).elim⟩

theorem bit_one_iff (x k : Nat) : ((x >>> k) &&& 1 = 1) ↔ x.testBit k = true := by
  rw [Nat.testBit, Nat.and_comm 1 (x >>> k), Nat.and_one_is_mod]
  have hlt : (x >>> k) % 2 < 2 := Nat.mod_lt _ (by decide)
  constructor
  · intro h
    simp [h]
  · intro h
    simp only [bne_iff_ne, ne_eq] at h
    omega

theorem closed_spec (adj mask : Nat) :
    ∀ n : Nat, closed adj mask n = true →
      ∀ u < n, mask.testBit u = true → ((adj >>> (u <<< 5)) &&& mask) ≠ 0
  | 0, _, _, hu, _ => by omega
  | n + 1, h, u, hu, hbit => by
    simp only [closed, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
    · exact closed_spec adj mask n h.2 u hlt hbit
    · have h1 : ((mask >>> u) &&& 1) = 1 := (bit_one_iff mask u).mpr hbit
      have hne0 : Nat.beq ((mask >>> u) &&& 1) 0 = false := by
        rw [h1]
        rfl
      rw [hne0] at h
      have h2 := h.1
      simp only [Bool.not_eq_true', nat_beq_false_iff] at h2
      exact h2

theorem exists_bit_lt (x : Nat) (hx : x ≠ 0) (hlt : x < 262144) :
    ∃ w < 18, x.testBit w = true := by
  by_contra hno
  push Not at hno
  apply hx
  apply Nat.eq_of_testBit_eq
  intro w
  rw [Nat.zero_testBit]
  by_cases hw : w < 18
  · exact Bool.eq_false_iff.mpr (hno w hw)
  · apply Nat.testBit_lt_two_pow
    have hpow : 262144 ≤ 2 ^ w :=
      le_trans (by decide : 262144 ≤ 2 ^ 18) (Nat.pow_le_pow_right (by decide) (by omega))
    omega

theorem leaf_step (M : List (List ℕ)) (adj mask : Nat)
    (hAdj : AdjOk M adj) (hlt : mask < 262144) (hcl : closed adj mask 18 = true)
    (u : Nat) (hu : u < 18) (hbit : mask.testBit u = true) :
    ∃ w : ℕ, w < 18 ∧ mask.testBit w = true ∧ w ∈ M.getD u [] := by
  have hne : ((adj >>> (u <<< 5)) &&& mask) ≠ 0 := closed_spec adj mask 18 hcl u hu hbit
  have hlt2 : ((adj >>> (u <<< 5)) &&& mask) < 262144 :=
    lt_of_le_of_lt Nat.and_le_right hlt
  obtain ⟨w, hw, htb⟩ := exists_bit_lt _ hne hlt2
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true] at htb
  exact ⟨w, hw, htb.2, hAdj u w hu hw htb.1⟩

theorem checkLeaf_sound (M : List (List ℕ)) (adj mA mB : Nat)
    (hAdj : AdjOk M adj) (h : checkLeaf adj mA mB = true) :
    ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  simp only [checkLeaf, Bool.and_eq_true, nat_beq_iff, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hdisj, hltA⟩, hltB⟩, h3⟩, h13⟩, hclA⟩, hclB⟩ := h
  have hbit3 : mA.testBit 3 = true := (bit_one_iff mA 3).mp h3
  have hbit13 : mB.testBit 13 = true := (bit_one_iff mB 13).mp h13
  have hstepA := leaf_step M adj mA hAdj hltA hclA
  have hstepB := leaf_step M adj mB hAdj hltB hclB
  let wA := mkWalk M mA hstepA 3 ⟨by decide, hbit3⟩
  let wB := mkWalk M mB hstepB 13 ⟨by decide, hbit13⟩
  refine ⟨fun i => (wA i).1, fun j => (wB j).1, rfl, rfl, fun i => ⟨?_, ?_⟩, fun i j hij => ?_⟩
  · exact (Classical.choose_spec (hstepA (wA i).1 (wA i).2.1 (wA i).2.2)).2.2
  · exact (Classical.choose_spec (hstepB (wB i).1 (wB i).2.1 (wB i).2.2)).2.2
  · dsimp only at hij
    have ha : mA.testBit (wA i).1 = true := (wA i).2.2
    have hb : mB.testBit (wA i).1 = true := by
      rw [hij]
      exact (wB j).2.2
    have hab : (mA &&& mB).testBit (wA i).1 = true := by
      rw [Nat.testBit_and, ha, hb]
      rfl
    rw [hdisj, Nat.zero_testBit] at hab
    exact Bool.false_ne_true hab

theorem extra_arc (L K : List ℕ) (hK : K.length ≤ 2) (h3 : 3 ≤ L.toFinset.card) :
    ∃ w ∈ L, w ∉ K := by
  by_contra hno
  push Not at hno
  have hsub : L.toFinset ⊆ K.toFinset := by
    intro x hx
    simp only [List.mem_toFinset] at hx ⊢
    exact hno x hx
  have h1 := Finset.card_le_card hsub
  have h2 := List.toFinset_card_le K
  omega

theorem baseList_len (u : Nat) (hu : u < 18) : (baseList.getD u []).length ≤ 2 := by
  have h := baseCheck_ok
  simp only [baseCheck, List.all_eq_true, List.mem_range, Bool.and_eq_true] at h
  have hu' := (h u hu).1
  simpa [Nat.ble_eq] using hu'

theorem baseAdj_mem (u w : Nat) (hu : u < 18) (hw : w < 18)
    (hbit : baseAdj.testBit ((u <<< 5) + w) = true) : w ∈ baseList.getD u [] := by
  have h := baseCheck_ok
  simp only [baseCheck, List.all_eq_true, List.mem_range, Bool.and_eq_true] at h
  have h2 := (h u hu).2 w hw
  have h1 : ((baseAdj >>> ((u <<< 5) + w)) &&& 1) = 1 := (bit_one_iff _ _).mpr hbit
  simp only [Bool.or_eq_true, Bool.not_eq_true', nat_beq_false_iff] at h2
  rcases h2 with hne | hmem
  · exact (hne h1).elim
  · simpa using hmem

theorem adjOk_add (M : List (List ℕ)) (adj v w : Nat)
    (hAdj : AdjOk M adj) (hv : v < 18) (hw : w < 18) (hmem : w ∈ M.getD v []) :
    AdjOk M (adj ||| (1 <<< ((v <<< 5) + w))) := by
  intro u z hu hz hbit
  rw [Nat.testBit_or, Bool.or_eq_true] at hbit
  rcases hbit with h1 | h2
  · exact hAdj u z hu hz h1
  · rw [Nat.testBit_shiftLeft] at h2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    have h1eq : (1 : Nat).testBit ((u <<< 5) + z - ((v <<< 5) + w)) = true := h2.2
    have hzero : (u <<< 5) + z - ((v <<< 5) + w) = 0 := by
      by_contra hnz
      have hgt : 1 < 2 ^ ((u <<< 5) + z - ((v <<< 5) + w)) := by
        have : 2 ^ 1 ≤ 2 ^ ((u <<< 5) + z - ((v <<< 5) + w)) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hf := Nat.testBit_lt_two_pow hgt
      rw [hf] at h1eq
      exact Bool.false_ne_true h1eq
    have heq : (u <<< 5) + z = (v <<< 5) + w := by omega
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq] at heq
    have huv : u = v := by omega
    have hzw : z = w := by omega
    subst huv
    subst hzw
    exact hmem

theorem verifyList_extract (adj v w : Nat) (hw : w < 18) (hne : w ≠ v)
    (hnb : baseAdj.testBit ((v <<< 5) + w) = false) :
    ∀ (k : Nat) (cs : List Cert), k ≤ w → verifyList adj v k cs = true →
      ∃ c ∈ cs, verify (adj ||| (1 <<< ((v <<< 5) + w))) c = true
  | k, [], hkw, hv => by
    rw [verifyList.eq_def, nat_beq_iff] at hv
    omega
  | k, c :: rest, hkw, hv => by
    rw [verifyList.eq_def] at hv
    simp only [Bool.and_eq_true] at hv
    by_cases heq : k = w
    · subst heq
      cases c with
      | skip =>
        have hs := hv.1
        simp only [Bool.or_eq_true, nat_beq_iff] at hs
        rcases hs with h1 | h2
        · exact (hne h1).elim
        · have hb := (bit_one_iff _ _).mp h2
          rw [hnb] at hb
          exact (Bool.false_ne_true hb).elim
      | leaf mA mB =>
        exact ⟨Cert.leaf mA mB, List.mem_cons_self, hv.1⟩
      | split v' cs' =>
        exact ⟨Cert.split v' cs', List.mem_cons_self, hv.1⟩
    · have hk1 : k + 1 ≤ w := by omega
      obtain ⟨c', hmem, hvc⟩ := verifyList_extract adj v w hw hne hnb (k + 1) rest hk1 hv.2
      exact ⟨c', List.mem_cons_of_mem c hmem, hvc⟩

theorem sizeOf_lt_split (v : Nat) (cs : List Cert) (c : Cert) (hc : c ∈ cs) :
    sizeOf c < sizeOf (Cert.split v cs) := by
  have h1 : sizeOf c < sizeOf cs := List.sizeOf_lt_of_mem hc
  simp only [Cert.split.sizeOf_spec]
  omega

theorem verify_sound (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 18 → (∀ w ∈ baseList.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 18 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (adj : Nat) (hAdj : AdjOk M adj) (c : Cert) (hv : verify adj c = true) :
    ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  cases c with
  | skip =>
    rw [verify] at hv
    exact (Bool.false_ne_true hv).elim
  | leaf mA mB =>
    rw [verify] at hv
    exact checkLeaf_sound M adj mA mB hAdj hv
  | split v cs =>
    rw [verify, Bool.and_eq_true, Nat.blt_eq] at hv
    obtain ⟨hvlt, hvl⟩ := hv
    obtain ⟨w, hwmem, hwnot⟩ :=
      extra_arc (M.getD v []) (baseList.getD v []) (baseList_len v hvlt) (hM v hvlt).2.2
    have hwb := (hM v hvlt).2.1 w hwmem
    have hnb : baseAdj.testBit ((v <<< 5) + w) = false := by
      cases hb : baseAdj.testBit ((v <<< 5) + w)
      · rfl
      · exact (hwnot (baseAdj_mem v w hvlt hwb.1 hb)).elim
    obtain ⟨c', hc'mem, hvc'⟩ :=
      verifyList_extract adj v w hwb.1 hwb.2 hnb 0 cs (Nat.zero_le w) hvl
    have _hlt : sizeOf c' < sizeOf (Cert.split v cs) := sizeOf_lt_split v cs c' hc'mem
    exact verify_sound M hM (adj ||| (1 <<< ((v <<< 5) + w)))
      (adjOk_add M adj v w hAdj hvlt hwb.1 hwmem) c' hvc'
termination_by sizeOf c

end PEqualNP.Outside.L_lib_29516

theorem PEqualNP.Outside.L_lib_29516 : (
  let N : List (List ℕ) := [[1, 9], [2, 11], [3, 4], [4, 5], [5, 13], [6, 14], [7, 15], [8, 16], [0, 1], [1, 10], [1, 2], [2, 12], [2, 3], [5, 6], [6, 7], [7, 8], [8, 17], [0, 8]]
  ∀ M : List (List ℕ), M.length = 18 →
    (∀ v : ℕ, v < 18 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 18 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  dsimp only
  intro M _hlen hM
  have hAdj0 : PEqualNP.Outside.L_lib_29516.AdjOk M PEqualNP.Outside.L_lib_29516.baseAdj := by
    intro u w hu hw hbit
    exact (hM u hu).1 w (PEqualNP.Outside.L_lib_29516.baseAdj_mem u w hu hw hbit)
  exact PEqualNP.Outside.L_lib_29516.verify_sound M hM
    PEqualNP.Outside.L_lib_29516.baseAdj hAdj0
    PEqualNP.Outside.L_lib_29516.cert PEqualNP.Outside.L_lib_29516.cert_ok
