import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30430

def NN : List (List ℕ) := [[1, 7], [2, 3], [0, 11], [2, 4], [0, 5], [2, 6], [0, 8], [1, 15], [2, 9], [0, 10], [0, 2], [0, 12], [1, 13], [0, 14], [0, 1], [1, 2]]

def needy : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

inductive Nd where
  | l : ℕ → Nd
  | n : ℕ → List (ℕ × Nd) → Nd

def pairs : List (ℕ × ℕ × List (ℕ × ℕ)) := [
(1915, 63620, [(14, 63620)]),
(14085, 32922, [(0, 14085), (4, 32922)]),
(12315, 36836, [(11, 36836)]),
(8219, 40932, [(12, 40932)]),
(27, 49124, [(13, 49124)]),
(14085, 32954, [(0, 14085), (5, 32954)]),
(14085, 33018, [(0, 14085), (6, 33018)]),
(13829, 33274, [(0, 13829), (8, 33274)]),
(13317, 33786, [(0, 13317), (9, 33786)]),
(12293, 34810, [(0, 12293), (10, 34810)]),
(8197, 40954, [(0, 8197), (10, 40954)]),
(5, 59386, [(0, 5), (10, 59386)]),
(30555, 32932, [(2, 32932)]),
(45061, 18426, [(0, 45061), (10, 18426)]),
(51025, 6286, [(0, 51025), (15, 51025)]),
(32793, 6278, [(0, 32793), (15, 32793)]),
(30751, 34784, [(10, 34784), (15, 34784)]),
(34627, 30908, [(1, 34627), (7, 30908), (14, 30908)]),
(1875, 63660, [(1, 1875), (14, 63660)]),
(1891, 63628, [(1, 1891), (14, 63628)]),
(63357, 130, [(0, 63357), (1, 130)]),
(59261, 6274, [(0, 59261), (1, 6274)]),
(34685, 24706, [(0, 34685), (1, 24706)]),
(1911, 63624, [(3, 63624), (14, 63624), (15, 63624)]),
(7, 65528, [(10, 65528), (14, 65528), (15, 65528)]),
(32639, 32896, [(15, 32896)]),
(17, 65518, [(0, 17)]),
(1537, 63998, [(0, 1537)]),
(833, 64702, [(0, 833)]),
(24577, 40958, [(0, 24577)]),
(891, 64644, [(14, 64644)]),
(16253, 49282, [(0, 16253), (1, 49282)]),
(14145, 32958, [(0, 14145), (2, 32958)]),
(32283, 33252, [(2, 33252)]),
(30843, 34692, [(2, 34692)]),
(14145, 35006, [(0, 14145), (11, 35006)]),
(5633, 59582, [(0, 5633), (12, 5633), (11, 59582)]),
(5977, 59558, [(0, 5977), (12, 5977), (11, 59558)]),
(3587, 61948, [(1, 3587), (2, 61948), (14, 61948)]),
(91, 65188, [(14, 65188)]),
(5635, 59900, [(1, 5635), (11, 59900), (14, 59900)]),
(14145, 51334, [(0, 14145), (11, 51334)]),
(1867, 63668, [(3, 1867), (14, 63668)]),
(14145, 32906, [(0, 14145), (3, 32906)]),
(1859, 63676, [(1, 1859), (14, 63676)]),
(1563, 63972, [(14, 63972)]),
(7947, 57524, [(3, 7947), (2, 57524), (14, 57524)]),
(3915, 61620, [(3, 3915), (2, 61620), (14, 61620)]),
(5643, 59892, [(3, 5643), (11, 59892), (14, 59892)]),
(10059, 55476, [(3, 10059), (12, 55476), (14, 55476)]),
(14193, 49290, [(0, 14193), (3, 49290)]),
(1899, 63636, [(3, 1899), (4, 63636), (14, 63636)]),
(22033, 43470, [(0, 22033), (12, 22033), (11, 43470), (13, 43470)]),
(20481, 43188, [(0, 20481), (12, 20481), (11, 43188), (13, 43188)]),
(25, 65510, [(0, 25)]),
(113, 65422, [(0, 113)]),
(3965, 61570, [(0, 3965), (1, 61570)]),
(16193, 32958, [(0, 16193), (2, 32958)]),
(3905, 57534, [(0, 3905), (2, 57534)]),
(12153, 36998, [(0, 12153), (2, 36998)])]

def D0 : List ℕ := [65404, 65521, 63482, 65507, 65486, 65435, 65214, 32637, 64763, 63998, 64506, 59390, 53245, 40958, 49148, 32761]

set_option maxRecDepth 100000 in
def tree : Nd :=
  .n 0 [(4, .n 14 [(4, .l 0),
  (8, .n 1 [(1537, .l 18),
  (16, .l 18),
  (32, .l 19),
  (320, .l 18),
  (128, .l 20),
  (2048, .l 21),
  (4096, .l 21),
  (8192, .l 22),
  (16384, .l 22),
  (32768, .l 31)]),
  (16, .n 1 [(1537, .l 44),
  (48, .n 10 [(2, .l 9),
  (24, .l 9),
  (992, .l 9),
  (6144, .l 10),
  (8192, .l 11),
  (16384, .l 11),
  (32768, .l 9)]),
  (320, .l 44),
  (128, .l 20),
  (2048, .l 21),
  (4096, .l 21),
  (8192, .l 22),
  (16384, .l 22),
  (32768, .l 31)]),
  (32, .l 39),
  (320, .l 45),
  (128, .l 0),
  (512, .l 39),
  (1024, .l 30),
  (2048, .l 0),
  (4096, .l 0),
  (8192, .l 0),
  (32768, .l 0)]),
  (8, .l 54),
  (16, .l 26),
  (32, .l 55),
  (64, .l 28),
  (256, .l 28),
  (512, .l 27),
  (1024, .l 27),
  (2048, .n 14 [(4, .l 0),
  (8, .n 1 [(1537, .l 18),
  (16, .l 18),
  (32, .l 19),
  (320, .l 18),
  (16512, .l 31),
  (2048, .n 2 [(2, .l 57),
  (24, .l 38),
  (32, .l 12),
  (64, .l 33),
  (32896, .l 12),
  (256, .l 33),
  (1536, .l 34),
  (4096, .l 38),
  (24576, .l 38)]),
  (4096, .l 56),
  (8192, .l 56),
  (32768, .l 31)]),
  (16, .n 2 [(2, .l 57),
  (8, .l 57),
  (16, .l 57),
  (32, .l 12),
  (64, .l 33),
  (32896, .l 12),
  (256, .l 33),
  (1536, .l 34),
  (4096, .l 59),
  (24576, .l 58)]),
  (32, .l 39),
  (320, .l 45),
  (128, .l 0),
  (512, .l 39),
  (1024, .l 30),
  (2048, .l 0),
  (4096, .l 0),
  (8192, .l 0),
  (32768, .l 0)]),
  (4096, .n 14 [(4, .l 0),
  (8, .n 11 [(2, .l 35),
  (32900, .l 2),
  (8, .l 35),
  (16, .l 35),
  (32, .l 2),
  (320, .l 2),
  (1536, .l 2),
  (8192, .n 1 [(1537, .l 18),
  (16, .l 18),
  (32, .l 19),
  (320, .l 18),
  (128, .l 20),
  (2048, .n 2 [(2, .l 32),
  (24, .l 32),
  (32, .l 12),
  (64, .l 33),
  (32896, .l 12),
  (256, .l 33),
  (1536, .l 34),
  (28672, .l 38)]),
  (4096, .l 40),
  (8192, .n 2 [(26, .l 32),
  (32, .l 12),
  (64, .l 33),
  (32896, .l 12),
  (256, .l 33),
  (1536, .l 34),
  (28672, .n 12 [(1, .l 36),
  (34980, .l 3),
  (8, .l 37),
  (16, .l 37),
  (320, .l 3),
  (1536, .l 3),
  (16384, .n 15 [(1, .n 13 [(10, .l 52),
  (34948, .l 4),
  (16, .l 53),
  (32, .l 4),
  (320, .l 4),
  (5632, .l 4)]),
  (30728, .n 3 [(1889, .n 10 [(2, .l 9),
  (1016, .l 9),
  (14336, .l 24),
  (16384, .l 13),
  (32768, .l 9)]),
  (2, .l 43),
  (32896, .l 23),
  (14336, .l 23),
  (16384, .l 23)]),
  (16, .n 10 [(2, .l 9),
  (1016, .l 9),
  (14336, .l 24),
  (16384, .l 13),
  (32768, .l 9)]),
  (1888, .n 10 [(2, .l 9),
  (24, .l 9),
  (992, .l 9),
  (14336, .l 24),
  (16384, .l 13),
  (32768, .l 9)]),
  (128, .l 25)])])]),
  (16384, .l 31),
  (32768, .l 31)]),
  (16384, .l 41)]),
  (16, .n 11 [(2, .l 35),
  (32900, .l 2),
  (8, .l 35),
  (16, .l 35),
  (32, .l 2),
  (320, .l 2),
  (1536, .l 2),
  (8192, .n 2 [(2, .l 32),
  (8, .l 32),
  (16, .l 32),
  (32, .l 12),
  (64, .l 33),
  (32896, .l 12),
  (256, .l 33),
  (1536, .l 34),
  (4096, .n 3 [(1537, .l 42),
  (2, .l 42),
  (32, .n 1 [(1537, .l 38),
  (8240, .n 12 [(1, .l 36),
  (34980, .l 3),
  (8, .l 37),
  (16, .l 37),
  (320, .l 3),
  (1536, .l 3),
  (16384, .n 10 [(2, .l 9),
  (24, .l 9),
  (992, .l 9),
  (14336, .n 13 [(10, .l 52),
  (34948, .l 4),
  (16, .l 53),
  (32, .l 4),
  (320, .l 4),
  (5632, .l 4)]),
  (16384, .l 13),
  (32768, .l 9)])]),
  (320, .l 44),
  (128, .l 20),
  (2048, .l 38),
  (4096, .l 40),
  (16384, .l 31),
  (32768, .l 31)]),
  (320, .l 42),
  (32896, .l 43),
  (2048, .l 47),
  (4096, .l 48),
  (8192, .n 12 [(1, .l 36),
  (34980, .l 3),
  (8, .l 37),
  (16, .l 37),
  (320, .l 3),
  (1536, .l 3),
  (16384, .l 49)]),
  (16384, .l 50)]),
  (24576, .n 3 [(1537, .l 42),
  (2, .l 42),
  (32, .n 1 [(1537, .l 38),
  (8240, .n 12 [(1, .l 36),
  (34980, .l 3),
  (8, .l 37),
  (16, .l 37),
  (320, .l 3),
  (1536, .l 3),
  (16384, .n 10 [(2, .l 9),
  (24, .l 9),
  (992, .l 9),
  (14336, .n 13 [(10, .l 52),
  (34948, .l 4),
  (16, .l 53),
  (32, .l 4),
  (320, .l 4),
  (5632, .l 4)]),
  (16384, .l 13),
  (32768, .l 9)])]),
  (320, .l 44),
  (128, .l 20),
  (2048, .l 38),
  (4096, .l 40),
  (16384, .l 31),
  (32768, .l 31)]),
  (64, .l 42),
  (32896, .l 43),
  (256, .l 42),
  (2048, .l 46),
  (4096, .l 46),
  (8192, .n 12 [(1, .l 36),
  (34980, .l 3),
  (8, .l 37),
  (16, .l 37),
  (320, .l 3),
  (1536, .l 3),
  (16384, .l 49)]),
  (16384, .l 50)])]),
  (16384, .l 41)]),
  (32, .l 39),
  (320, .l 45),
  (128, .l 0),
  (512, .l 39),
  (1024, .l 30),
  (2048, .l 0),
  (4096, .l 0),
  (8192, .l 0),
  (32768, .l 0)]),
  (8192, .l 29),
  (16384, .l 29),
  (32768, .n 14 [(4, .l 0),
  (8, .n 1 [(1537, .l 18),
  (16, .l 18),
  (32, .l 19),
  (320, .l 18),
  (128, .l 20),
  (2048, .l 21),
  (4096, .l 21),
  (24576, .l 22),
  (32768, .n 15 [(1, .l 14),
  (8, .l 15),
  (16, .l 14),
  (32, .n 10 [(2, .l 13),
  (16408, .l 13),
  (992, .l 13),
  (14336, .l 24),
  (32768, .l 16)]),
  (1856, .l 14),
  (128, .l 25),
  (14336, .n 2 [(28698, .n 10 [(2, .l 13),
  (17400, .l 13),
  (47104, .l 24)]),
  (32, .l 12),
  (64, .l 33),
  (32896, .l 12),
  (256, .l 33),
  (1536, .l 34)]),
  (16384, .l 14)])]),
  (16, .n 1 [(1537, .l 44),
  (48, .n 3 [(1539, .l 42),
  (32, .n 15 [(1, .l 14),
  (8, .l 15),
  (16, .l 14),
  (32, .n 10 [(2, .l 13),
  (16408, .l 13),
  (992, .l 13),
  (14336, .l 24),
  (32768, .l 16)]),
  (1856, .l 14),
  (128, .l 25),
  (14336, .n 2 [(28698, .n 10 [(2, .l 13),
  (17400, .l 13),
  (47104, .l 24)]),
  (32, .l 12),
  (64, .l 33),
  (32896, .l 12),
  (256, .l 33),
  (1536, .l 34)]),
  (16384, .l 14)]),
  (64, .l 42),
  (49280, .n 15 [(1, .l 14),
  (8, .l 15),
  (16, .l 14),
  (32, .n 10 [(2, .l 13),
  (16408, .l 13),
  (992, .l 13),
  (14336, .l 24),
  (32768, .l 16)]),
  (1856, .l 14),
  (128, .l 25),
  (14336, .n 2 [(28698, .n 10 [(2, .l 13),
  (17400, .l 13),
  (47104, .l 24)]),
  (32, .l 12),
  (64, .l 33),
  (32896, .l 12),
  (256, .l 33),
  (1536, .l 34)]),
  (16384, .l 14)]),
  (256, .l 42),
  (2048, .n 2 [(10, .n 15 [(1, .l 14),
  (8, .l 15),
  (16, .l 14),
  (32, .n 10 [(2, .l 13),
  (16408, .l 13),
  (992, .l 13),
  (14336, .l 24),
  (32768, .l 16)]),
  (1856, .l 14),
  (128, .l 25),
  (14336, .n 10 [(2, .l 13),
  (17400, .l 13),
  (47104, .l 24)]),
  (16384, .l 14)]),
  (24592, .l 46),
  (32, .l 12),
  (64, .l 33),
  (32896, .l 12),
  (256, .l 33),
  (1536, .l 34),
  (4096, .l 47)]),
  (4096, .n 15 [(1, .l 14),
  (8, .l 15),
  (16, .l 14),
  (32, .n 2 [(4106, .n 10 [(2, .l 13),
  (16408, .l 13),
  (992, .l 13),
  (14336, .l 24),
  (32768, .l 16)]),
  (24592, .l 46),
  (32, .l 12),
  (64, .l 33),
  (32896, .l 12),
  (256, .l 33),
  (1536, .l 34)]),
  (1856, .l 14),
  (128, .l 25),
  (14336, .n 2 [(4106, .n 10 [(2, .l 13),
  (17400, .l 13),
  (47104, .l 24)]),
  (24592, .l 46),
  (32, .l 12),
  (64, .l 33),
  (32896, .l 12),
  (256, .l 33),
  (1536, .l 34)]),
  (16384, .l 14)]),
  (8192, .n 15 [(1, .l 14),
  (8, .l 15),
  (16, .l 14),
  (32, .n 10 [(2, .l 13),
  (16408, .l 13),
  (992, .l 13),
  (14336, .l 24),
  (32768, .l 16)]),
  (1856, .l 14),
  (128, .l 25),
  (14336, .n 2 [(28698, .n 10 [(2, .l 13),
  (17400, .l 13),
  (47104, .l 24)]),
  (32, .l 12),
  (64, .l 33),
  (32896, .l 12),
  (256, .l 33),
  (1536, .l 34)]),
  (16384, .l 14)])]),
  (320, .l 44),
  (128, .l 20),
  (2048, .l 21),
  (4096, .l 21),
  (24576, .l 22),
  (32768, .n 3 [(1539, .l 42),
  (32, .n 15 [(1, .l 14),
  (8, .l 15),
  (16, .l 14),
  (32, .n 10 [(2, .l 13),
  (16408, .l 13),
  (992, .l 13),
  (14336, .l 24),
  (32768, .l 16)]),
  (1856, .l 14),
  (128, .l 25),
  (14336, .n 2 [(28698, .n 10 [(2, .l 13),
  (17400, .l 13),
  (47104, .l 24)]),
  (32, .l 12),
  (64, .l 33),
  (32896, .l 12),
  (256, .l 33),
  (1536, .l 34)]),
  (16384, .l 14)]),
  (64, .l 42),
  (49280, .n 15 [(1, .l 14),
  (8, .l 15),
  (16, .l 14),
  (32, .n 10 [(2, .l 13),
  (16408, .l 13),
  (992, .l 13),
  (14336, .l 24),
  (32768, .l 16)]),
  (1856, .l 14),
  (128, .l 25),
  (14336, .n 2 [(28698, .n 10 [(2, .l 13),
  (17400, .l 13),
  (47104, .l 24)]),
  (32, .l 12),
  (64, .l 33),
  (32896, .l 12),
  (256, .l 33),
  (1536, .l 34)]),
  (16384, .l 14)]),
  (256, .l 42),
  (2048, .n 2 [(10, .n 15 [(1, .l 14),
  (8, .l 15),
  (16, .l 14),
  (32, .n 10 [(2, .l 13),
  (16408, .l 13),
  (992, .l 13),
  (14336, .l 24),
  (32768, .l 16)]),
  (1856, .l 14),
  (128, .l 25),
  (14336, .n 10 [(2, .l 13),
  (17400, .l 13),
  (47104, .l 24)]),
  (16384, .l 14)]),
  (24592, .l 46),
  (32, .l 12),
  (64, .l 33),
  (32896, .l 12),
  (256, .l 33),
  (1536, .l 34),
  (4096, .l 47)]),
  (4096, .n 15 [(1, .l 14),
  (8, .l 15),
  (16, .l 14),
  (32, .n 2 [(4106, .n 10 [(2, .l 13),
  (16408, .l 13),
  (992, .l 13),
  (14336, .l 24),
  (32768, .l 16)]),
  (24592, .l 46),
  (32, .l 12),
  (64, .l 33),
  (32896, .l 12),
  (256, .l 33),
  (1536, .l 34)]),
  (1856, .l 14),
  (128, .l 25),
  (14336, .n 2 [(4106, .n 10 [(2, .l 13),
  (17400, .l 13),
  (47104, .l 24)]),
  (24592, .l 46),
  (32, .l 12),
  (64, .l 33),
  (32896, .l 12),
  (256, .l 33),
  (1536, .l 34)]),
  (16384, .l 14)]),
  (8192, .n 15 [(1, .l 14),
  (8, .l 15),
  (16, .l 14),
  (32, .n 10 [(2, .l 13),
  (16408, .l 13),
  (992, .l 13),
  (14336, .l 24),
  (32768, .l 16)]),
  (1856, .l 14),
  (128, .l 25),
  (14336, .n 2 [(28698, .n 10 [(2, .l 13),
  (17400, .l 13),
  (47104, .l 24)]),
  (32, .l 12),
  (64, .l 33),
  (32896, .l 12),
  (256, .l 33),
  (1536, .l 34)]),
  (16384, .l 14)])])]),
  (32, .l 39),
  (320, .l 45),
  (128, .l 0),
  (512, .l 39),
  (1024, .l 30),
  (2048, .l 0),
  (4096, .l 0),
  (8192, .l 0),
  (32768, .l 0)])]

def closedS (rel : List (ℕ × ℕ)) (S : ℕ) : Bool :=
  (List.range 16).all (fun v => !S.testBit v || (NN.getD v []).any (fun w => S.testBit w) ||
    (needy.contains v && rel.contains (v, S)))

def dflt : ℕ × ℕ × List (ℕ × ℕ) := (0, 0, [])

def baseOK (e : ℕ × ℕ × List (ℕ × ℕ)) : Bool :=
  closedS e.2.2 e.1 && closedS e.2.2 e.2.1 && e.1.testBit 0 && e.2.1.testBit 7 && (e.1 &&& e.2.1) == 0

theorem base : ∀ i, i < 60 → baseOK (pairs.getD i dflt) = true := by decide +kernel

def leafOK (dom : ℕ → ℕ) (rel : List (ℕ × ℕ)) : Bool :=
  rel.all (fun c => (dom c.1 &&& c.2) == dom c.1)

def upd (dom : ℕ → ℕ) (v ws : ℕ) : ℕ → ℕ :=
  fun u => if u = v then dom v &&& ws else dom u

def cov : List (ℕ × Nd) → ℕ
  | [] => 0
  | c :: cs => c.1 ||| cov cs

def chk : ℕ → (ℕ → ℕ) → Nd → Bool
  | 0, _, _ => false
  | _ + 1, dom, Nd.l i => decide (i < 60) && leafOK dom (pairs.getD i dflt).2.2
  | f + 1, dom, Nd.n v ch => needy.contains v && (dom v &&& cov ch) == dom v &&
        ch.all (fun c => chk f (upd dom v c.1) c.2)

def Works (a : ℕ → ℕ) (S : ℕ) : Prop :=
  ∀ v, v < 16 → S.testBit v = true →
    (∃ w ∈ NN.getD v [], S.testBit w = true) ∨ (v ∈ needy ∧ S.testBit (a v) = true)

theorem land_sub {d s x : ℕ} (h : ((d &&& s) == d) = true) (hx : d.testBit x = true) :
    s.testBit x = true := by
  have h' : d &&& s = d := by simpa using h
  rw [← h', Nat.testBit_land] at hx
  simp only [Bool.and_eq_true] at hx
  exact hx.2

theorem cov_mem : ∀ (ch : List (ℕ × Nd)) (x : ℕ), (cov ch).testBit x = true →
    ∃ c ∈ ch, c.1.testBit x = true
  | [], x, h => by simp [cov] at h
  | c :: cs, x, h => by
    simp only [cov, Nat.testBit_lor, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨c, List.mem_cons_self, h⟩
    · obtain ⟨c', hc', h'⟩ := cov_mem cs x h
      exact ⟨c', List.mem_cons_of_mem _ hc', h'⟩

theorem closedS_works (dom : ℕ → ℕ) (a : ℕ → ℕ) (ha : ∀ v ∈ needy, (dom v).testBit (a v) = true)
    (rel : List (ℕ × ℕ)) (hl : leafOK dom rel = true)
    (S : ℕ) (h : closedS rel S = true) : Works a S := by
  intro v hv hS
  have := List.all_eq_true.mp h v (List.mem_range.mpr hv)
  simp only [hS, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.any_eq_true,
    Bool.and_eq_true, List.contains_iff_mem] at this
  rcases this with ⟨w, hw, hwS⟩ | ⟨hn, hrel⟩
  · exact Or.inl ⟨w, hw, hwS⟩
  · have hsub := List.all_eq_true.mp hl (v, S) hrel
    exact Or.inr ⟨hn, land_sub hsub (ha v hn)⟩

theorem chk_sound (a : ℕ → ℕ) : ∀ (f : ℕ) (dom : ℕ → ℕ) (t : Nd),
    chk f dom t = true → (∀ v ∈ needy, (dom v).testBit (a v) = true) →
    ∃ i, Works a (pairs.getD i dflt).1 ∧ Works a (pairs.getD i dflt).2.1 ∧
      (pairs.getD i dflt).1.testBit 0 = true ∧ (pairs.getD i dflt).2.1.testBit 7 = true ∧
      ((pairs.getD i dflt).1 &&& (pairs.getD i dflt).2.1) = 0
  | 0, _, _, h, _ => by simp [chk] at h
  | f + 1, dom, Nd.l i, h, ha => by
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hi, hl⟩ := h
    have hb := base i hi
    simp only [baseOK, Bool.and_eq_true] at hb
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hb
    exact ⟨i, closedS_works dom a ha _ hl _ h1, closedS_works dom a ha _ hl _ h2, h3, h4,
      by simpa using h5⟩
  | f + 1, dom, Nd.n v ch, h, ha => by
    simp only [chk, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true] at h
    obtain ⟨⟨hn, hcov⟩, hch⟩ := h
    obtain ⟨c, hc, hac⟩ := cov_mem ch (a v) (land_sub hcov (ha v hn))
    apply chk_sound a f (upd dom v c.1) c.2 (hch c hc)
    intro u hu
    unfold upd
    split_ifs with e
    · subst e
      rw [Nat.testBit_land, ha u hu, hac]
      rfl
    · exact ha u hu

def dom0 : ℕ → ℕ := fun v => D0.getD v 0

set_option maxRecDepth 100000 in
theorem cert : chk 12 dom0 tree = true := by decide +kernel

theorem needy_card : ∀ v ∈ needy, ((NN.getD v []).toFinset).card ≤ 2 := by decide

theorem D0spec : ∀ v, v < 16 → ∀ w, w < 16 →
    (D0.getD v 0).testBit w = (decide (w ≠ v) && !((NN.getD v []).contains w)) := by decide +kernel

theorem main (M : List (List ℕ)) (hl : M.length = 16)
    (hM : ∀ v : ℕ, v < 16 → (∀ w ∈ NN.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 7 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  classical
  have needy_lt : ∀ v ∈ needy, v < 16 := by decide
  have hex : ∀ v ∈ needy, ∃ w ∈ M.getD v [], w ∉ NN.getD v [] := by
    intro v hv
    by_contra hc
    push_neg at hc
    have hsub : (M.getD v []).toFinset ⊆ (NN.getD v []).toFinset := by
      intro w hw
      simp only [List.mem_toFinset] at hw ⊢
      exact hc w hw
    have := Finset.card_le_card hsub
    have h3 := (hM v (needy_lt v hv)).2.2
    have h2 := needy_card v hv
    omega
  let a : ℕ → ℕ := fun v => if h : ∃ w ∈ M.getD v [], w ∉ NN.getD v [] then h.choose else 0
  have ha_mem : ∀ v ∈ needy, a v ∈ M.getD v [] ∧ a v ∉ NN.getD v [] := by
    intro v hv
    have h := hex v hv
    simp only [a, dif_pos h]
    exact h.choose_spec
  have ha : ∀ v ∈ needy, (dom0 v).testBit (a v) = true := by
    intro v hv
    obtain ⟨h1, h2⟩ := ha_mem v hv
    obtain ⟨hlt, hne⟩ := (hM v (needy_lt v hv)).2.1 _ h1
    show (D0.getD v 0).testBit (a v) = true
    rw [D0spec v (needy_lt v hv) (a v) hlt]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
    refine ⟨hne, ?_⟩
    cases hc : (NN.getD v []).contains (a v) with
    | false => rfl
    | true => exact absurd (List.contains_iff_mem.mp hc) h2
  obtain ⟨i, hP, hQ, h3, h7, hdisj⟩ := chk_sound a 12 dom0 tree cert ha
  set P := (pairs.getD i dflt).1
  set Q := (pairs.getD i dflt).2.1
  have succ : ∀ S : ℕ, Works a S → ∀ v, v < 16 → S.testBit v = true →
      ∃ w ∈ M.getD v [], S.testBit w = true := by
    intro S hS v hv hvS
    rcases hS v hv hvS with ⟨w, hw, hwS⟩ | ⟨hn, haS⟩
    · exact ⟨w, (hM v hv).1 w hw, hwS⟩
    · exact ⟨a v, (ha_mem v hn).1, haS⟩
  let sP : ℕ → ℕ := fun v => if h : ∃ w ∈ M.getD v [], P.testBit w = true then h.choose else 0
  let sQ : ℕ → ℕ := fun v => if h : ∃ w ∈ M.getD v [], Q.testBit w = true then h.choose else 0
  let p : ℕ → ℕ := fun m => Nat.rec 0 (fun _ x => sP x) m
  let q : ℕ → ℕ := fun m => Nat.rec 7 (fun _ x => sQ x) m
  have hpP : ∀ m, p m < 16 ∧ P.testBit (p m) = true := by
    intro m
    induction m with
    | zero => exact ⟨(by decide : 0 < 16), h3⟩
    | succ m ih =>
      have h := succ P hP (p m) ih.1 ih.2
      show sP (p m) < 16 ∧ P.testBit (sP (p m)) = true
      simp only [sP, dif_pos h]
      exact ⟨((hM (p m) ih.1).2.1 _ h.choose_spec.1).1, h.choose_spec.2⟩
  have hqQ : ∀ m, q m < 16 ∧ Q.testBit (q m) = true := by
    intro m
    induction m with
    | zero => exact ⟨(by decide : 7 < 16), h7⟩
    | succ m ih =>
      have h := succ Q hQ (q m) ih.1 ih.2
      show sQ (q m) < 16 ∧ Q.testBit (sQ (q m)) = true
      simp only [sQ, dif_pos h]
      exact ⟨((hM (q m) ih.1).2.1 _ h.choose_spec.1).1, h.choose_spec.2⟩
  refine ⟨p, q, rfl, rfl, ?_, ?_⟩
  · intro m
    constructor
    · have h := succ P hP (p m) (hpP m).1 (hpP m).2
      show sP (p m) ∈ M.getD (p m) []
      simp only [sP, dif_pos h]
      exact h.choose_spec.1
    · have h := succ Q hQ (q m) (hqQ m).1 (hqQ m).2
      show sQ (q m) ∈ M.getD (q m) []
      simp only [sQ, dif_pos h]
      exact h.choose_spec.1
  · intro m k e
    have h1 := (hpP m).2
    have h2 := (hqQ k).2
    rw [e] at h1
    have h4 : (P &&& Q).testBit (q k) = true := by
      rw [Nat.testBit_land, h1, h2]
      rfl
    rw [hdisj, Nat.zero_testBit] at h4
    exact absurd h4 (by decide)

end PEqualNP.Outside.L_lib_30430

theorem PEqualNP.Outside.L_lib_30430 : (
  let N : List (List ℕ) := [[1, 7], [2, 3], [0, 11], [2, 4], [0, 5], [2, 6], [0, 8], [1, 15], [2, 9], [0, 10], [0, 2], [0, 12], [1, 13], [0, 14], [0, 1], [1, 2]]
  ∀ M : List (List ℕ), M.length = 16 →
    (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 7 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M hl hM
  exact PEqualNP.Outside.L_lib_30430.main M hl hM
