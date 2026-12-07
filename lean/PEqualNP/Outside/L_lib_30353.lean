import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30353

def baseList : List (List ℕ) :=
  [[1, 7], [2, 9], [3, 11], [4, 12], [5, 13], [0, 6], [0, 14], [1, 8],
   [1, 2], [2, 10], [2, 3], [3, 4], [4, 5], [5, 6], [0, 1]]

def baseAdj : Nat :=
  0x3006000300018000c0404000601024001004120201010080802040082

inductive Cert where
  | skip
  | leaf (mA mB : Nat)
  | split (v : Nat) (cs : List Cert)

def closed (adj mask : Nat) : Nat → Bool
  | 0 => true
  | u + 1 =>
    (match Nat.beq ((mask >>> u) &&& 1) 0 with
     | true => true
     | false => !(Nat.beq ((adj >>> (u <<< 4)) &&& mask) 0)) && closed adj mask u

def checkLeaf (adj mA mB : Nat) : Bool :=
  Nat.beq (mA &&& mB) 0 &&
  Nat.blt mA 32768 && Nat.blt mB 32768 &&
  Nat.beq ((mA >>> 4) &&& 1) 1 && Nat.beq ((mB >>> 13) &&& 1) 1 &&
  closed adj mA 15 && closed adj mB 15

mutual
  def verify (adj : Nat) : Cert → Bool
    | Cert.skip => false
    | Cert.leaf mA mB => checkLeaf adj mA mB
    | Cert.split v cs => Nat.blt v 15 && verifyList adj v 0 cs

  def verifyList (adj v w : Nat) : List Cert → Bool
    | [] => Nat.beq w 15
    | c :: rest =>
      (match c with
       | Cert.skip => Nat.beq w v || Nat.beq ((baseAdj >>> ((v <<< 4) + w)) &&& 1) 1
       | Cert.leaf mA mB => checkLeaf (adj ||| (1 <<< ((v <<< 4) + w))) mA mB
       | Cert.split v' cs' => verify (adj ||| (1 <<< ((v <<< 4) + w))) (Cert.split v' cs')) &&
      verifyList adj v (w + 1) rest
end

def baseCheck : Bool :=
  (List.range 15).all fun u =>
    Nat.ble (baseList.getD u []).length 2 &&
    (List.range 15).all fun w =>
      !(Nat.beq ((baseAdj >>> ((u <<< 4) + w)) &&& 1) 1) || (baseList.getD u []).contains w

def AdjOk (M : List (List ℕ)) (adj : Nat) : Prop :=
  ∀ u w : ℕ, u < 15 → w < 15 → adj.testBit ((u <<< 4) + w) = true → w ∈ M.getD u []

noncomputable def mkWalk (M : List (List ℕ)) (mask : Nat)
    (hstep : ∀ u : ℕ, u < 15 → mask.testBit u = true →
      ∃ w : ℕ, w < 15 ∧ mask.testBit w = true ∧ w ∈ M.getD u [])
    (s : Nat) (hs : s < 15 ∧ mask.testBit s = true) :
    ℕ → { u : ℕ // u < 15 ∧ mask.testBit u = true }
  | 0 => ⟨s, hs⟩
  | i + 1 =>
    let cur := mkWalk M mask hstep s hs i
    ⟨Classical.choose (hstep cur.1 cur.2.1 cur.2.2),
      (Classical.choose_spec (hstep cur.1 cur.2.1 cur.2.2)).1,
      (Classical.choose_spec (hstep cur.1 cur.2.1 cur.2.2)).2.1⟩

def cert : Cert :=
  .split 4 [
    .leaf 2453 30314,
    .split 8 [
      .leaf 30 29153,
      .skip,
      .skip,
      .leaf 2070 30697,
      .split 11 [.leaf 1562 31205, .leaf 433 28230, .leaf 1562 31205, .skip, .skip, .leaf 1562 31205, .leaf 1562 31205, .leaf 1562 31205, .leaf 1562 31205, .leaf 433 28230, .leaf 433 28230, .skip, .leaf 1562 31205, .leaf 1562 31205, .leaf 1562 31205],
      .leaf 30 29153,
      .leaf 30 29153,
      .leaf 30 29153,
      .skip,
      .leaf 2070 30697,
      .leaf 2070 30697,
      .split 2 [.leaf 1562 29157, .leaf 22 32745, .skip, .skip, .leaf 22 32745, .leaf 1562 29157, .leaf 16470 16297, .leaf 1562 29157, .leaf 1562 29157, .leaf 534 32233, .leaf 1046 31209, .skip, .leaf 1562 29157, .leaf 1562 29157, .leaf 16406 16361],
      .leaf 30 29153,
      .leaf 30 29153,
      .leaf 30 29153
    ],
    .leaf 2068 30699,
    .split 11 [.leaf 24 32743, .leaf 24 32743, .leaf 24 32743, .skip, .skip, .leaf 24 32743, .leaf 24 32743, .leaf 24 32743, .leaf 24 32743, .leaf 24 32743, .leaf 24 32743, .skip, .leaf 24 32743, .leaf 24 32743, .leaf 24 32743],
    .skip,
    .skip,
    .split 5 [
      .skip,
      .leaf 2517 30250,
      .split 8 [.leaf 60 25025, .skip, .skip, .leaf 18518 14249, .leaf 465 32302, .leaf 16478 12705, .leaf 60 25025, .leaf 60 25025, .skip, .leaf 18518 14249, .leaf 18518 14249, .leaf 2513 30254, .leaf 16478 12705, .leaf 60 25025, .leaf 60 25025],
      .leaf 2135 13864,
      .split 11 [.leaf 48 28615, .leaf 48 28615, .leaf 48 28615, .skip, .skip, .leaf 18010 14757, .leaf 48 28615, .leaf 48 28615, .leaf 48 28615, .leaf 48 28615, .leaf 48 28615, .skip, .leaf 18010 14757, .leaf 48 28615, .leaf 48 28615],
      .skip,
      .skip,
      .split 0 [.skip, .skip, .leaf 2133 30634, .leaf 18518 13865, .leaf 81 32686, .leaf 16478 12321, .leaf 190 24641, .skip, .leaf 2389 30378, .leaf 18518 13865, .leaf 18518 13865, .leaf 2129 30638, .leaf 16478 12321, .leaf 190 24641, .leaf 190 24641],
      .split 7 [.leaf 318 24769, .skip, .leaf 2261 30506, .leaf 18518 13993, .leaf 209 32558, .leaf 16478 12449, .leaf 318 24769, .skip, .skip, .leaf 18518 13993, .leaf 18518 13993, .leaf 2257 30510, .leaf 16478 12449, .leaf 318 24769, .leaf 318 24769],
      .leaf 2135 13864,
      .leaf 2135 13864,
      .split 2 [.leaf 2096 26567, .leaf 2096 26567, .skip, .skip, .leaf 87 15912, .leaf 18010 12709, .leaf 2096 26567, .leaf 2096 26567, .leaf 2096 26567, .leaf 2096 26567, .leaf 2096 26567, .skip, .leaf 18010 12709, .leaf 2096 26567, .leaf 2096 26567],
      .leaf 95 12320,
      .leaf 95 12320,
      .leaf 2517 30250
    ],
    .leaf 2452 30315,
    .leaf 2324 30443,
    .split 1 [
      .leaf 540 29155,
      .skip,
      .skip,
      .leaf 2580 30187,
      .split 11 [
        .leaf 1560 31207,
        .leaf 1560 31207,
        .leaf 1560 31207,
        .skip,
        .skip,
        .leaf 1560 31207,
        .leaf 1560 31207,
        .leaf 1560 31207,
        .leaf 1560 31207,
        .split 14 [
          .skip,
          .skip,
          .leaf 51 28612,
          .leaf 2580 29800,
          .split 8 [
            .leaf 433 28230,
            .skip,
            .skip,
            .leaf 441 28230,
            .leaf 433 28230,
            .leaf 433 28230,
            .leaf 540 29153,
            .leaf 433 28230,
            .skip,
            .split 10 [
              .leaf 1937 30830,
              .leaf 445 28226,
              .skip,
              .skip,
              .leaf 1552 31215,
              .split 12 [
                .split 5 [.skip, .leaf 50 32717, .leaf 2100 30667, .leaf 56 32711, .leaf 48 32719, .skip, .skip, .leaf 2484 30283, .leaf 2356 30411, .leaf 1584 31183, .leaf 1072 31695, .leaf 2096 30671, .leaf 4144 28615, .leaf 540 13344, .leaf 16432 16335],
                .leaf 2485 30282,
                .leaf 1969 30798,
                .leaf 2485 30282,
                .skip,
                .skip,
                .leaf 2485 30282,
                .split 0 [.skip, .skip, .leaf 2101 30666, .leaf 57 32710, .leaf 49 32718, .leaf 49 32718, .leaf 540 29793, .skip, .leaf 2357 30410, .leaf 1585 31182, .leaf 1073 31694, .leaf 2097 30670, .leaf 4145 28614, .leaf 540 29793, .leaf 540 29793],
                .split 7 [.leaf 177 32590, .skip, .leaf 2229 30538, .leaf 185 32582, .leaf 177 32590, .leaf 177 32590, .leaf 540 29921, .skip, .skip, .leaf 1713 31054, .leaf 1201 31566, .leaf 2225 30542, .leaf 4273 28486, .leaf 540 29921, .leaf 540 29921],
                .leaf 2485 30282,
                .leaf 2485 30282,
                .leaf 1969 30798,
                .skip,
                .leaf 2485 30282,
                .leaf 2485 30282
              ],
              .leaf 445 28226,
              .leaf 1936 30831,
              .leaf 1808 30959,
              .leaf 445 28226,
              .skip,
              .leaf 445 28226,
              .split 3 [.leaf 5648 27119, .leaf 2485 26186, .leaf 6065 26702, .skip, .skip, .leaf 5648 27119, .leaf 2485 26186, .leaf 5648 27119, .leaf 5648 27119, .leaf 2485 26186, .leaf 2485 26186, .leaf 6065 26702, .skip, .leaf 2485 26186, .leaf 2485 26186],
              .leaf 445 28226,
              .leaf 445 28226
            ],
            .leaf 1465 27206,
            .split 2 [.leaf 1560 29159, .leaf 2481 26182, .skip, .skip, .leaf 532 32233, .leaf 1560 29159, .leaf 2481 26182, .leaf 1560 29159, .leaf 1560 29159, .leaf 2481 26182, .leaf 2481 26182, .skip, .leaf 1560 29159, .leaf 2481 26182, .leaf 2481 26182],
            .leaf 4529 28230,
            .leaf 540 29153,
            .leaf 540 29153
          ],
          .leaf 540 28768,
          .leaf 51 28612,
          .leaf 51 28612,
          .leaf 51 28612,
          .leaf 51 28612,
          .leaf 51 28612,
          .leaf 51 28612,
          .leaf 540 28768,
          .leaf 51 28612,
          .skip
        ],
        .split 8 [
          .leaf 433 28230,
          .skip,
          .skip,
          .leaf 441 28230,
          .leaf 433 28230,
          .leaf 433 28230,
          .leaf 540 29153,
          .leaf 433 28230,
          .skip,
          .split 9 [.leaf 945 27718, .leaf 445 25154, .skip, .leaf 953 27718, .leaf 945 27718, .leaf 945 27718, .leaf 445 25154, .leaf 945 27718, .leaf 945 27718, .skip, .skip, .leaf 2576 30191, .leaf 5041 27718, .leaf 445 25154, .leaf 445 25154],
          .leaf 2580 30185,
          .split 2 [.leaf 1560 29159, .leaf 2481 26182, .skip, .skip, .leaf 532 32233, .leaf 1560 29159, .leaf 2481 26182, .leaf 1560 29159, .leaf 1560 29159, .leaf 2481 26182, .leaf 2481 26182, .skip, .leaf 1560 29159, .leaf 2481 26182, .leaf 2481 26182],
          .leaf 4529 28230,
          .leaf 540 29153,
          .leaf 540 29153
        ],
        .skip,
        .leaf 1560 31207,
        .leaf 1560 31207,
        .leaf 1560 31207
      ],
      .leaf 540 29155,
      .leaf 445 24642,
      .leaf 540 29155,
      .leaf 540 29155,
      .skip,
      .leaf 2580 30187,
      .split 2 [.leaf 917 31850, .leaf 1560 29159, .skip, .skip, .leaf 532 32235, .leaf 1560 29159, .leaf 1560 29159, .leaf 916 31851, .leaf 788 31979, .leaf 532 32235, .leaf 1556 31211, .skip, .leaf 1560 29159, .leaf 1560 29159, .leaf 1560 29159],
      .leaf 540 29155,
      .leaf 445 24642,
      .leaf 445 24642
    ],
    .split 11 [
      .leaf 1048 31719,
      .leaf 1048 31719,
      .leaf 1048 31719,
      .skip,
      .skip,
      .leaf 1048 31719,
      .leaf 1048 31719,
      .leaf 1048 31719,
      .leaf 1048 31719,
      .leaf 1048 31719,
      .split 2 [
        .leaf 1048 29671,
        .leaf 1048 29671,
        .skip,
        .skip,
        .split 9 [
          .leaf 1044 31723,
          .leaf 437 25154,
          .skip,
          .leaf 1044 31723,
          .split 8 [
            .leaf 433 28230,
            .skip,
            .skip,
            .leaf 441 28230,
            .leaf 433 28230,
            .leaf 433 28230,
            .leaf 1044 31209,
            .leaf 433 28230,
            .skip,
            .leaf 945 27718,
            .split 10 [
              .leaf 1425 31342,
              .leaf 437 28226,
              .skip,
              .skip,
              .leaf 1040 31727,
              .split 12 [
                .split 5 [.skip, .leaf 54 32713, .leaf 52 32715, .leaf 56 32711, .leaf 48 32719, .skip, .skip, .leaf 436 32331, .leaf 308 32459, .leaf 560 32207, .leaf 1072 31695, .leaf 2096 30671, .leaf 4144 28615, .leaf 1044 14376, .leaf 16438 16329],
                .leaf 437 32330,
                .leaf 1457 31310,
                .leaf 437 32330,
                .skip,
                .skip,
                .leaf 437 32330,
                .split 0 [.skip, .skip, .leaf 53 32714, .leaf 57 32710, .leaf 49 32718, .leaf 49 32718, .leaf 1044 30825, .skip, .leaf 309 32458, .leaf 561 32206, .leaf 1073 31694, .leaf 2097 30670, .leaf 4145 28614, .leaf 1044 30825, .leaf 1044 30825],
                .split 7 [.leaf 177 32590, .skip, .leaf 181 32586, .leaf 185 32582, .leaf 177 32590, .leaf 177 32590, .leaf 1044 30953, .skip, .skip, .leaf 689 32078, .leaf 1201 31566, .leaf 2225 30542, .leaf 4273 28486, .leaf 1044 30953, .leaf 1044 30953],
                .leaf 437 32330,
                .leaf 437 32330,
                .leaf 437 32330,
                .skip,
                .leaf 437 32330,
                .leaf 437 32330
              ],
              .leaf 437 28226,
              .leaf 1424 31343,
              .leaf 1296 31471,
              .leaf 437 28226,
              .skip,
              .leaf 437 28226,
              .split 3 [.leaf 5136 27631, .leaf 437 28234, .leaf 5553 27214, .skip, .skip, .leaf 5136 27631, .leaf 437 28234, .leaf 5136 27631, .leaf 5136 27631, .leaf 437 28234, .leaf 437 28234, .leaf 437 28234, .skip, .leaf 437 28234, .leaf 437 28234],
              .leaf 437 28226,
              .leaf 437 28226
            ],
            .leaf 1044 31209,
            .leaf 4529 28230,
            .leaf 1044 31209,
            .leaf 1044 31209
          ],
          .leaf 1044 31723,
          .leaf 437 25154,
          .leaf 1044 31723,
          .leaf 1044 31723,
          .skip,
          .skip,
          .leaf 1044 31723,
          .leaf 1044 31723,
          .leaf 437 25154,
          .leaf 437 25154
        ],
        .leaf 1048 29671,
        .leaf 1048 29671,
        .leaf 1048 29671,
        .leaf 1048 29671,
        .leaf 1048 29671,
        .split 9 [
          .leaf 1044 31723,
          .leaf 445 25154,
          .skip,
          .leaf 1044 31723,
          .split 8 [
            .leaf 433 28230,
            .skip,
            .skip,
            .leaf 441 28230,
            .leaf 433 28230,
            .leaf 433 28230,
            .leaf 1044 31209,
            .leaf 433 28230,
            .skip,
            .leaf 945 27718,
            .split 10 [
              .leaf 1425 31342,
              .leaf 445 28226,
              .skip,
              .skip,
              .leaf 1040 31727,
              .split 12 [
                .split 5 [.skip, .leaf 2102 30665, .leaf 2100 30667, .leaf 56 32711, .leaf 48 32719, .skip, .skip, .leaf 2484 30283, .leaf 2356 30411, .leaf 560 32207, .leaf 1072 31695, .leaf 2096 30671, .leaf 4144 28615, .leaf 1044 14376, .leaf 18486 14281],
                .leaf 2485 30282,
                .leaf 1457 31310,
                .leaf 2485 30282,
                .skip,
                .skip,
                .leaf 2485 30282,
                .split 0 [.skip, .skip, .leaf 2101 30666, .leaf 57 32710, .leaf 49 32718, .leaf 49 32718, .leaf 1044 30825, .skip, .leaf 2357 30410, .leaf 561 32206, .leaf 1073 31694, .leaf 2097 30670, .leaf 4145 28614, .leaf 1044 30825, .leaf 1044 30825],
                .split 7 [.leaf 177 32590, .skip, .leaf 2229 30538, .leaf 185 32582, .leaf 177 32590, .leaf 177 32590, .leaf 1044 30953, .skip, .skip, .leaf 689 32078, .leaf 1201 31566, .leaf 2225 30542, .leaf 4273 28486, .leaf 1044 30953, .leaf 1044 30953],
                .leaf 2485 30282,
                .leaf 2485 30282,
                .leaf 1457 31310,
                .skip,
                .leaf 2485 30282,
                .leaf 2485 30282
              ],
              .leaf 445 28226,
              .leaf 1424 31343,
              .leaf 1296 31471,
              .leaf 445 28226,
              .skip,
              .leaf 445 28226,
              .split 3 [.leaf 5136 27631, .leaf 2485 26186, .leaf 5553 27214, .skip, .skip, .leaf 5136 27631, .leaf 2485 26186, .leaf 5136 27631, .leaf 5136 27631, .leaf 2485 26186, .leaf 2485 26186, .leaf 5553 27214, .skip, .leaf 2485 26186, .leaf 2485 26186],
              .leaf 445 28226,
              .leaf 445 28226
            ],
            .leaf 2481 26182,
            .leaf 4529 28230,
            .leaf 1044 31209,
            .leaf 1044 31209
          ],
          .leaf 1044 31723,
          .leaf 445 25154,
          .leaf 1044 31723,
          .leaf 1044 31723,
          .skip,
          .skip,
          .leaf 1044 31723,
          .leaf 1044 31723,
          .leaf 445 25154,
          .leaf 445 25154
        ],
        .skip,
        .leaf 1048 29671,
        .leaf 1048 29671,
        .leaf 1048 29671
      ],
      .skip,
      .leaf 1048 31719,
      .leaf 1048 31719,
      .leaf 1048 31719
    ],
    .leaf 2064 30703,
    .split 3 [.leaf 4112 28655, .leaf 2485 26186, .leaf 4112 28655, .skip, .skip, .leaf 4112 28655, .leaf 2485 26186, .leaf 4112 28655, .leaf 4112 28655, .leaf 2485 26186, .leaf 2485 26186, .leaf 4112 28655, .skip, .leaf 2485 26186, .leaf 2485 26186],
    .skip,
    .split 8 [
      .leaf 16414 12769,
      .skip,
      .skip,
      .leaf 18454 14313,
      .split 11 [.leaf 17946 14821, .leaf 433 28230, .leaf 433 28230, .skip, .skip, .leaf 17946 14821, .leaf 433 28230, .leaf 17946 14821, .leaf 17946 14821, .leaf 433 28230, .leaf 433 28230, .skip, .leaf 17946 14821, .leaf 433 28230, .leaf 433 28230],
      .leaf 16414 12769,
      .leaf 16414 12769,
      .leaf 16414 12769,
      .skip,
      .leaf 18454 14313,
      .leaf 18454 14313,
      .split 2 [.leaf 17946 12773, .leaf 2481 26182, .skip, .skip, .leaf 16406 16361, .leaf 17946 12773, .leaf 2481 26182, .leaf 17946 12773, .leaf 17946 12773, .leaf 2481 26182, .leaf 2481 26182, .skip, .leaf 17946 12773, .leaf 2481 26182, .leaf 2481 26182],
      .leaf 16414 12769,
      .leaf 16414 12769,
      .split 5 [
        .skip,
        .leaf 62 25025,
        .leaf 60 25025,
        .leaf 56 25025,
        .leaf 48 25025,
        .skip,
        .skip,
        .split 0 [.skip, .skip, .leaf 18453 14250, .leaf 18454 13929, .leaf 16401 16302, .leaf 16414 12385, .leaf 190 24897, .skip, .leaf 190 24897, .leaf 18454 13929, .leaf 18454 13929, .leaf 18449 14254, .leaf 16414 12385, .leaf 190 24897, .leaf 190 24897],
        .split 7 [.leaf 318 24769, .skip, .leaf 18581 14122, .leaf 18454 14057, .leaf 16529 16174, .leaf 16414 12513, .leaf 318 24769, .skip, .skip, .leaf 18454 14057, .leaf 18454 14057, .leaf 18577 14126, .leaf 16414 12513, .leaf 318 24769, .leaf 318 24769],
        .leaf 572 25025,
        .leaf 1084 25025,
        .leaf 2096 25025,
        .leaf 4144 25025,
        .leaf 16415 12320,
        .split 14 [
          .skip,
          .skip,
          .leaf 18452 14315,
          .split 10 [.leaf 16440 10179, .leaf 445 26178, .skip, .skip, .leaf 17938 14829, .leaf 16408 14307, .leaf 445 26178, .leaf 16440 10179, .leaf 16440 10179, .leaf 445 26178, .skip, .leaf 19986 12781, .leaf 16408 14307, .leaf 445 26178, .leaf 445 26178],
          .leaf 16400 16367,
          .split 12 [.leaf 16432 16335, .leaf 2485 30282, .leaf 16432 16335, .leaf 2485 30282, .skip, .skip, .leaf 2485 30282, .leaf 16432 16335, .leaf 16432 16335, .leaf 2485 30282, .leaf 2485 30282, .leaf 16432 16335, .skip, .leaf 2485 30282, .leaf 2485 30282],
          .leaf 63 25024,
          .leaf 63 25024,
          .leaf 63 25024,
          .split 1 [.leaf 16956 8643, .skip, .skip, .leaf 18964 13803, .leaf 16402 16365, .leaf 16924 12771, .leaf 445 24642, .leaf 16956 8643, .leaf 16956 8643, .skip, .leaf 18964 13803, .leaf 18450 14317, .leaf 16924 12771, .leaf 445 24642, .leaf 445 24642],
          .split 9 [.leaf 17468 9155, .leaf 445 25154, .skip, .leaf 19476 13291, .leaf 16914 15853, .leaf 17436 13283, .leaf 445 25154, .leaf 17468 9155, .leaf 17468 9155, .skip, .skip, .leaf 18962 13805, .leaf 17436 13283, .leaf 445 25154, .leaf 445 25154],
          .leaf 18448 14319,
          .split 3 [.leaf 20528 12239, .leaf 2485 26186, .leaf 20528 12239, .skip, .skip, .leaf 20496 12271, .leaf 2485 26186, .leaf 20528 12239, .leaf 20528 12239, .leaf 2485 26186, .leaf 2485 26186, .leaf 20528 12239, .skip, .leaf 2485 26186, .leaf 2485 26186],
          .leaf 63 25024,
          .skip
        ]
      ]
    ]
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
      ∀ u < n, mask.testBit u = true → ((adj >>> (u <<< 4)) &&& mask) ≠ 0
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

theorem exists_bit_lt (x : Nat) (hx : x ≠ 0) (hlt : x < 32768) :
    ∃ w < 15, x.testBit w = true := by
  by_contra hno
  push Not at hno
  apply hx
  apply Nat.eq_of_testBit_eq
  intro w
  rw [Nat.zero_testBit]
  by_cases hw : w < 15
  · exact Bool.eq_false_iff.mpr (hno w hw)
  · apply Nat.testBit_lt_two_pow
    have hpow : 32768 ≤ 2 ^ w :=
      le_trans (by decide : 32768 ≤ 2 ^ 15) (Nat.pow_le_pow_right (by decide) (by omega))
    omega

theorem leaf_step (M : List (List ℕ)) (adj mask : Nat)
    (hAdj : AdjOk M adj) (hlt : mask < 32768) (hcl : closed adj mask 15 = true)
    (u : Nat) (hu : u < 15) (hbit : mask.testBit u = true) :
    ∃ w : ℕ, w < 15 ∧ mask.testBit w = true ∧ w ∈ M.getD u [] := by
  have hne : ((adj >>> (u <<< 4)) &&& mask) ≠ 0 := closed_spec adj mask 15 hcl u hu hbit
  have hlt2 : ((adj >>> (u <<< 4)) &&& mask) < 32768 :=
    lt_of_le_of_lt Nat.and_le_right hlt
  obtain ⟨w, hw, htb⟩ := exists_bit_lt _ hne hlt2
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true] at htb
  exact ⟨w, hw, htb.2, hAdj u w hu hw htb.1⟩

theorem checkLeaf_sound (M : List (List ℕ)) (adj mA mB : Nat)
    (hAdj : AdjOk M adj) (h : checkLeaf adj mA mB = true) :
    ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  simp only [checkLeaf, Bool.and_eq_true, nat_beq_iff, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hdisj, hltA⟩, hltB⟩, h4⟩, h13⟩, hclA⟩, hclB⟩ := h
  have hbit4 : mA.testBit 4 = true := (bit_one_iff mA 4).mp h4
  have hbit13 : mB.testBit 13 = true := (bit_one_iff mB 13).mp h13
  have hstepA := leaf_step M adj mA hAdj hltA hclA
  have hstepB := leaf_step M adj mB hAdj hltB hclB
  let wA := mkWalk M mA hstepA 4 ⟨by decide, hbit4⟩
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

theorem baseList_len (u : Nat) (hu : u < 15) : (baseList.getD u []).length ≤ 2 := by
  have h := baseCheck_ok
  simp only [baseCheck, List.all_eq_true, List.mem_range, Bool.and_eq_true] at h
  have hu' := (h u hu).1
  simpa [Nat.ble_eq] using hu'

theorem baseAdj_mem (u w : Nat) (hu : u < 15) (hw : w < 15)
    (hbit : baseAdj.testBit ((u <<< 4) + w) = true) : w ∈ baseList.getD u [] := by
  have h := baseCheck_ok
  simp only [baseCheck, List.all_eq_true, List.mem_range, Bool.and_eq_true] at h
  have h2 := (h u hu).2 w hw
  have h1 : ((baseAdj >>> ((u <<< 4) + w)) &&& 1) = 1 := (bit_one_iff _ _).mpr hbit
  simp only [Bool.or_eq_true, Bool.not_eq_true', nat_beq_false_iff] at h2
  rcases h2 with hne | hmem
  · exact (hne h1).elim
  · simpa using hmem

theorem adjOk_add (M : List (List ℕ)) (adj v w : Nat)
    (hAdj : AdjOk M adj) (hv : v < 15) (hw : w < 15) (hmem : w ∈ M.getD v []) :
    AdjOk M (adj ||| (1 <<< ((v <<< 4) + w))) := by
  intro u z hu hz hbit
  rw [Nat.testBit_or, Bool.or_eq_true] at hbit
  rcases hbit with h1 | h2
  · exact hAdj u z hu hz h1
  · rw [Nat.testBit_shiftLeft] at h2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    have h1eq : (1 : Nat).testBit ((u <<< 4) + z - ((v <<< 4) + w)) = true := h2.2
    have hzero : (u <<< 4) + z - ((v <<< 4) + w) = 0 := by
      by_contra hnz
      have hgt : 1 < 2 ^ ((u <<< 4) + z - ((v <<< 4) + w)) := by
        have : 2 ^ 1 ≤ 2 ^ ((u <<< 4) + z - ((v <<< 4) + w)) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hf := Nat.testBit_lt_two_pow hgt
      rw [hf] at h1eq
      exact Bool.false_ne_true h1eq
    have heq : (u <<< 4) + z = (v <<< 4) + w := by omega
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq] at heq
    have huv : u = v := by omega
    have hzw : z = w := by omega
    subst huv
    subst hzw
    exact hmem

theorem verifyList_extract (adj v w : Nat) (hw : w < 15) (hne : w ≠ v)
    (hnb : baseAdj.testBit ((v <<< 4) + w) = false) :
    ∀ (k : Nat) (cs : List Cert), k ≤ w → verifyList adj v k cs = true →
      ∃ c ∈ cs, verify (adj ||| (1 <<< ((v <<< 4) + w))) c = true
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
    (hM : ∀ v : ℕ, v < 15 → (∀ w ∈ baseList.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (adj : Nat) (hAdj : AdjOk M adj) (c : Cert) (hv : verify adj c = true) :
    ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 13 ∧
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
    have hnb : baseAdj.testBit ((v <<< 4) + w) = false := by
      cases hb : baseAdj.testBit ((v <<< 4) + w)
      · rfl
      · exact (hwnot (baseAdj_mem v w hvlt hwb.1 hb)).elim
    obtain ⟨c', hc'mem, hvc'⟩ :=
      verifyList_extract adj v w hwb.1 hwb.2 hnb 0 cs (Nat.zero_le w) hvl
    have _hlt : sizeOf c' < sizeOf (Cert.split v cs) := sizeOf_lt_split v cs c' hc'mem
    exact verify_sound M hM (adj ||| (1 <<< ((v <<< 4) + w)))
      (adjOk_add M adj v w hAdj hvlt hwb.1 hwmem) c' hvc'
termination_by sizeOf c

end PEqualNP.Outside.L_lib_30353

theorem PEqualNP.Outside.L_lib_30353 : (
  let N : List (List ℕ) := [[1, 7], [2, 9], [3, 11], [4, 12], [5, 13], [0, 6], [0, 14], [1, 8], [1, 2], [2, 10], [2, 3], [3, 4], [4, 5], [5, 6], [0, 1]]
  ∀ M : List (List ℕ), M.length = 15 →
    (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  dsimp only
  intro M _hlen hM
  have hAdj0 : PEqualNP.Outside.L_lib_30353.AdjOk M PEqualNP.Outside.L_lib_30353.baseAdj := by
    intro u w hu hw hbit
    exact (hM u hu).1 w (PEqualNP.Outside.L_lib_30353.baseAdj_mem u w hu hw hbit)
  exact PEqualNP.Outside.L_lib_30353.verify_sound M hM
    PEqualNP.Outside.L_lib_30353.baseAdj hAdj0
    PEqualNP.Outside.L_lib_30353.cert PEqualNP.Outside.L_lib_30353.cert_ok
