import Mathlib.Data.Int.Init
import Mathlib.Tactic.Basic

namespace PEqualNP.Outside.L_lib_28044

def step (left right : Fin 3) : ℤ :=
  if left < right then 1 else if right < left then -1 else 0

lemma step_reverse : ∀ left right : Fin 3, step left right = -step right left := by
  decide

lemma step_odd : ∀ left right : Fin 3, left ≠ right → step left right % 2 = 1 := by
  decide

lemma add_zeros {left right : ℤ} (one : left = 0) (two : right = 0) : left + right = 0 := by
  rw [one, two]
  rfl

lemma square : ∀ first second third fourth : Fin 3,
    first ≠ second → second ≠ third → third ≠ fourth → fourth ≠ first →
    step first second + step second third + step third fourth + step fourth first = 0 := by
  decide

def edge (col : ℕ → Fin 3) (left right : ℕ) : ℤ :=
  if left < right then step (col left) (col right) else -step (col right) (col left)

lemma edge_eq (col : ℕ → Fin 3) (left right : ℕ) :
    edge col left right = step (col left) (col right) := by
  unfold edge
  by_cases less : left < right
  · exact if_pos less
  · rw [if_neg less]
    exact (step_reverse _ _).symm

lemma face (col : ℕ → Fin 3) (first second third fourth : ℕ)
    (one : col first ≠ col second) (two : col second ≠ col third)
    (three : col third ≠ col fourth) (four : col fourth ≠ col first) :
    edge col first second + edge col second third + edge col third fourth +
      edge col fourth first = 0 := by
  simp only [edge_eq]
  exact square _ _ _ _ one two three four

end PEqualNP.Outside.L_lib_28044

open PEqualNP.Outside.L_lib_28044

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_28044 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 69), (0, 71), (1, 47), (1, 51), (1, 65), (2, 10), (2, 40), (2, 58), (2, 93), (3, 28), (3, 74), (3, 84), (3, 95), (4, 37), (4, 69), (4, 73), (5, 32), (5, 67), (5, 72), (5, 91), (6, 16), (6, 47), (6, 61), (6, 63), (7, 31), (7, 74), (7, 75), (7, 78), (8, 9), (8, 33), (8, 86), (8, 92), (9, 69), (9, 94), (10, 36), (10, 56), (10, 81), (11, 34), (11, 57), (11, 75), (11, 78), (12, 18), (12, 39), (12, 62), (12, 65), (13, 28), (13, 55), (13, 84), (13, 89), (14, 37), (14, 42), (14, 44), (14, 73), (15, 49), (15, 69), (15, 90), (16, 64), (16, 66), (16, 72), (17, 25), (17, 54), (17, 61), (17, 63), (18, 42), (18, 59), (18, 73), (19, 35), (19, 41), (19, 69), (19, 71), (20, 34), (20, 35), (20, 37), (20, 44), (20, 78), (21, 22), (21, 26), (21, 36), (21, 85), (22, 30), (22, 76), (22, 93), (23, 29), (23, 33), (23, 48), (23, 68), (24, 45), (24, 70), (24, 80), (24, 87), (25, 41), (25, 50), (25, 52), (26, 46), (26, 62), (26, 76), (27, 34), (27, 35), (27, 37), (27, 69), (28, 40), (28, 58), (29, 54), (29, 77), (29, 95), (30, 31), (30, 44), (30, 78), (31, 58), (31, 93), (32, 45), (32, 53), (32, 80), (33, 77), (33, 94), (34, 82), (36, 90), (36, 93), (38, 53), (38, 69), (38, 80), (39, 66), (39, 67), (39, 72), (40, 56), (40, 89), (41, 61), (41, 88), (42, 62), (42, 76), (43, 49), (43, 53), (43, 69), (44, 76), (45, 64), (45, 72), (46, 67), (46, 85), (46, 91), (47, 66), (47, 71), (48, 70), (48, 87), (48, 94), (49, 85), (49, 91), (50, 54), (50, 84), (50, 95), (51, 59), (51, 69), (52, 55), (52, 84), (52, 88), (53, 91), (54, 68), (55, 69), (56, 69), (57, 82), (57, 86), (57, 92), (58, 74), (59, 65), (59, 83), (60, 69), (60, 70), (60, 94), (61, 71), (62, 67), (63, 64), (63, 68), (64, 87), (65, 66), (68, 87), (69, 81), (69, 82), (69, 83), (69, 86), (69, 88), (69, 89), (69, 96), (70, 96), (73, 83), (74, 79), (75, 79), (75, 92), (77, 79), (77, 92), (79, 95), (80, 96), (81, 90), (85, 90)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E equal coloring
  subst E
  obtain ⟨col, proper⟩ := coloring
  simp only [List.forall_mem_cons, List.forall_mem_nil, Prod.fst, Prod.snd, and_true] at proper
  rcases proper with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73, h74, h75, h76, h77, h78, h79, h80, h81, h82, h83, h84, h85, h86, h87, h88, h89, h90, h91, h92, h93, h94, h95, h96, h97, h98, h99, h100, h101, h102, h103, h104, h105, h106, h107, h108, h109, h110, h111, h112, h113, h114, h115, h116, h117, h118, h119, h120, h121, h122, h123, h124, h125, h126, h127, h128, h129, h130, h131, h132, h133, h134, h135, h136, h137, h138, h139, h140, h141, h142, h143, h144, h145, h146, h147, h148, h149, h150, h151, h152, h153, h154, h155, h156, h157, h158, h159, h160, h161, h162, h163, h164, h165, h166, h167, h168, h169, h170, h171, h172, h173, h174, h175, h176, h177, h178, h179, h180, h181, h182, h183, h184, h185, h186, h187, h188, h189, h190, h191, h192, _⟩
  have face0 := face col 7 31 30 78 h25 h106.symm h108 h28.symm
  have face1 := face col 31 30 22 93 h106.symm h80.symm h82 h110.symm
  have face2 := face col 30 22 76 44 h80.symm h81 h134.symm h107.symm
  have face3 := face col 22 76 26 21 h81 h96.symm h77.symm h76
  have face4 := face col 76 26 62 42 h96.symm h95 h129.symm h130
  have face5 := face col 26 62 67 46 h95 h169 h137.symm h94.symm
  have face6 := face col 62 67 39 12 h169 h123.symm h43.symm h44
  have face7 := face col 67 39 72 5 h123.symm h124 h19.symm h18
  have face8 := face col 39 72 16 66 h124 h59.symm h58 h122.symm
  have face9 := face col 72 16 64 45 h59.symm h57 h135.symm h136
  have face10 := face col 16 64 63 6 h57 h170.symm h24.symm h21
  have face11 := face col 64 63 68 87 h170.symm h171 h174 h172.symm
  have face12 := face col 63 68 54 17 h171 h156.symm h61.symm h63
  have face13 := face col 68 54 29 23 h156.symm h103.symm h83.symm h86
  have face14 := face col 54 29 95 50 h103.symm h105 h149.symm h147
  have face15 := face col 29 95 79 77 h105 h189.symm h187.symm h104.symm
  have face16 := face col 95 79 74 3 h189.symm h184.symm h11.symm h13
  have face17 := face col 79 74 7 75 h184.symm h26.symm h27 h185
  have face18 := face col 74 7 31 58 h26.symm h25 h109 h162
  have face19 := face col 7 78 11 75 h28 h41.symm h40 h27.symm
  have face20 := face col 31 93 2 58 h110 h9.symm h8 h109.symm
  have face21 := face col 30 44 20 78 h107 h74.symm h75 h108.symm
  have face22 := face col 22 21 36 93 h76.symm h78 h118 h82.symm
  have face23 := face col 76 42 14 44 h130.symm h51.symm h52 h134
  have face24 := face col 26 46 85 21 h94 h138 h79.symm h77
  have face25 := face col 62 12 18 42 h44.symm h42 h64 h129
  have face26 := face col 67 5 91 46 h18.symm h20 h139.symm h137
  have face27 := face col 39 66 65 12 h122 h173.symm h45.symm h43
  have face28 := face col 72 45 32 5 h136.symm h111.symm h17.symm h19
  have face29 := face col 16 6 47 66 h21.symm h22 h140 h58.symm
  have face30 := face col 64 87 24 45 h172 h90.symm h87 h135
  have face31 := face col 63 17 61 6 h63.symm h62 h23.symm h24
  have face32 := face col 68 23 48 87 h86.symm h85 h143 h174.symm
  have face33 := face col 54 50 25 17 h147.symm h92.symm h60.symm h61
  have face34 := face col 29 77 33 23 h104 h114.symm h84.symm h83
  have face35 := face col 95 3 84 50 h13.symm h12 h148.symm h149
  have face36 := face col 79 75 92 77 h185.symm h186 h188.symm h187
  have face37 := face col 74 58 28 3 h162.symm h102.symm h10.symm h11
  have face38 := face col 58 2 40 28 h8.symm h7 h101.symm h102
  have face39 := face col 78 20 34 11 h75.symm h71 h38.symm h41
  have face40 := face col 93 36 10 2 h118.symm h35.symm h6.symm h9
  have face41 := face col 44 14 37 20 h52.symm h50 h73.symm h74
  have face42 := face col 21 85 90 36 h79 h192 h117.symm h78.symm
  have face43 := face col 42 18 73 14 h64.symm h66 h53.symm h51
  have face44 := face col 46 91 49 85 h139 h146.symm h145 h138.symm
  have face45 := face col 12 65 59 18 h45 h163.symm h65.symm h42.symm
  have face46 := face col 5 32 53 91 h17 h112 h155 h20.symm
  have face47 := face col 66 47 1 65 h140.symm h3.symm h5 h173
  have face48 := face col 45 24 80 32 h87.symm h89 h113.symm h111
  have face49 := face col 6 61 71 47 h23 h168 h141.symm h22.symm
  have face50 := face col 87 48 70 24 h143.symm h142 h88.symm h90
  have face51 := face col 17 25 41 61 h60 h91 h127 h62.symm
  have face52 := face col 23 33 94 48 h84 h115 h144.symm h85.symm
  have face53 := face col 50 84 52 25 h148 h153.symm h93.symm h92
  have face54 := face col 77 92 8 33 h188 h32.symm h30 h114
  have face55 := face col 3 28 13 84 h10 h46.symm h48 h12.symm
  have face56 := face col 75 11 57 92 h40.symm h39 h161 h186.symm
  have face57 := face col 11 34 82 57 h38 h116 h159.symm h39.symm
  have face58 := face col 2 10 56 40 h6 h36 h125.symm h7.symm
  have face59 := face col 20 37 27 34 h73 h99.symm h97 h71.symm
  have face60 := face col 36 90 81 10 h117 h191.symm h37.symm h35
  have face61 := face col 14 73 4 37 h53 h16.symm h14 h50.symm
  have face62 := face col 85 49 15 90 h145.symm h54.symm h56 h192.symm
  have face63 := face col 18 59 83 73 h65 h164 h183.symm h66.symm
  have face64 := face col 91 53 43 49 h155.symm h132.symm h131 h146
  have face65 := face col 65 1 51 59 h5.symm h4 h150 h163
  have face66 := face col 32 80 38 53 h113 h121.symm h119 h112.symm
  have face67 := face col 47 71 0 1 h141 h2.symm h0 h3
  have face68 := face col 24 70 96 80 h88 h182 h190.symm h89.symm
  have face69 := face col 61 41 19 71 h127.symm h68.symm h70 h168.symm
  have face70 := face col 48 94 60 70 h144 h167.symm h166 h142.symm
  have face71 := face col 25 52 88 41 h93 h154 h128.symm h91.symm
  have face72 := face col 33 8 9 94 h30.symm h29 h34 h115.symm
  have face73 := face col 84 13 55 52 h48.symm h47 h152.symm h153
  have face74 := face col 92 57 86 8 h161.symm h160 h31.symm h32
  have face75 := face col 28 40 89 13 h101 h126 h49.symm h46
  have face76 := face col 40 56 69 89 h125 h158 h180 h126.symm
  have face77 := face col 34 27 69 82 h97.symm h100 h176 h116.symm
  have face78 := face col 10 81 69 56 h37 h175.symm h158.symm h36.symm
  have face79 := face col 37 4 69 27 h14.symm h15 h100.symm h99
  have face80 := face col 90 15 69 81 h56.symm h55 h175 h191
  have face81 := face col 73 83 69 4 h183 h177.symm h15.symm h16
  have face82 := face col 49 43 69 15 h131.symm h133 h55.symm h54
  have face83 := face col 59 51 69 83 h150.symm h151 h177 h164.symm
  have face84 := face col 53 38 69 43 h119.symm h120 h133.symm h132
  have face85 := face col 1 0 69 51 h0.symm h1 h151.symm h4.symm
  have face86 := face col 80 96 69 38 h190 h181.symm h120.symm h121
  have face87 := face col 71 19 69 0 h70.symm h69 h1.symm h2
  have face88 := face col 70 60 69 96 h166.symm h165 h181 h182.symm
  have face89 := face col 41 88 69 19 h128 h179.symm h69.symm h68
  have face90 := face col 94 9 69 60 h34.symm h33 h165.symm h167
  have face91 := face col 52 55 69 88 h152 h157 h179 h154.symm
  have face92 := face col 8 86 69 9 h31 h178.symm h33.symm h29.symm
  have face93 := face col 13 89 69 55 h49 h180.symm h157.symm h47.symm
  have face94 := face col 57 82 69 86 h159 h176.symm h178 h160.symm
  simp only [edge, Nat.reduceLT, ite_true, ite_false] at face0 face1 face2 face3 face4 face5 face6 face7 face8 face9 face10 face11 face12 face13 face14 face15 face16 face17 face18 face19 face20 face21 face22 face23 face24 face25 face26 face27 face28 face29 face30 face31 face32 face33 face34 face35 face36 face37 face38 face39 face40 face41 face42 face43 face44 face45 face46 face47 face48 face49 face50 face51 face52 face53 face54 face55 face56 face57 face58 face59 face60 face61 face62 face63 face64 face65 face66 face67 face68 face69 face70 face71 face72 face73 face74 face75 face76 face77 face78 face79 face80 face81 face82 face83 face84 face85 face86 face87 face88 face89 face90 face91 face92 face93 face94
  have odd0 := step_odd (col 7) (col 31) h25
  have odd1 := step_odd (col 30) (col 31) h106
  have odd2 := step_odd (col 22) (col 30) h80
  have odd3 := step_odd (col 22) (col 76) h81
  have odd4 := step_odd (col 26) (col 76) h96
  have odd5 := step_odd (col 26) (col 62) h95
  have odd6 := step_odd (col 62) (col 67) h169
  have odd7 := step_odd (col 39) (col 67) h123
  have odd8 := step_odd (col 39) (col 72) h124
  have odd9 := step_odd (col 16) (col 72) h59
  have odd10 := step_odd (col 16) (col 64) h57
  have odd11 := step_odd (col 63) (col 64) h170
  have odd12 := step_odd (col 63) (col 68) h171
  have odd13 := step_odd (col 54) (col 68) h156
  have odd14 := step_odd (col 29) (col 54) h103
  have odd15 := step_odd (col 29) (col 95) h105
  have odd16 := step_odd (col 79) (col 95) h189
  have odd17 := step_odd (col 74) (col 79) h184
  have odd18 := step_odd (col 7) (col 74) h26
  have aggregate := add_zeros (add_zeros (add_zeros (add_zeros (add_zeros (add_zeros (face0) (face1)) (add_zeros (face2) (add_zeros (face3) (face4)))) (add_zeros (add_zeros (face5) (add_zeros (face6) (face7))) (add_zeros (face8) (add_zeros (face9) (face10))))) (add_zeros (add_zeros (add_zeros (face11) (add_zeros (face12) (face13))) (add_zeros (face14) (add_zeros (face15) (face16)))) (add_zeros (add_zeros (face17) (add_zeros (face18) (face19))) (add_zeros (face20) (add_zeros (face21) (face22)))))) (add_zeros (add_zeros (add_zeros (add_zeros (face23) (add_zeros (face24) (face25))) (add_zeros (face26) (add_zeros (face27) (face28)))) (add_zeros (add_zeros (face29) (add_zeros (face30) (face31))) (add_zeros (face32) (add_zeros (face33) (face34))))) (add_zeros (add_zeros (add_zeros (face35) (add_zeros (face36) (face37))) (add_zeros (face38) (add_zeros (face39) (face40)))) (add_zeros (add_zeros (face41) (add_zeros (face42) (face43))) (add_zeros (face44) (add_zeros (face45) (face46))))))) (add_zeros (add_zeros (add_zeros (add_zeros (add_zeros (face47) (add_zeros (face48) (face49))) (add_zeros (face50) (add_zeros (face51) (face52)))) (add_zeros (add_zeros (face53) (add_zeros (face54) (face55))) (add_zeros (face56) (add_zeros (face57) (face58))))) (add_zeros (add_zeros (add_zeros (face59) (add_zeros (face60) (face61))) (add_zeros (face62) (add_zeros (face63) (face64)))) (add_zeros (add_zeros (face65) (add_zeros (face66) (face67))) (add_zeros (face68) (add_zeros (face69) (face70)))))) (add_zeros (add_zeros (add_zeros (add_zeros (face71) (add_zeros (face72) (face73))) (add_zeros (face74) (add_zeros (face75) (face76)))) (add_zeros (add_zeros (face77) (add_zeros (face78) (face79))) (add_zeros (face80) (add_zeros (face81) (face82))))) (add_zeros (add_zeros (add_zeros (face83) (add_zeros (face84) (face85))) (add_zeros (face86) (add_zeros (face87) (face88)))) (add_zeros (add_zeros (face89) (add_zeros (face90) (face91))) (add_zeros (face92) (add_zeros (face93) (face94)))))))
  clear face0 face1 face2 face3 face4 face5 face6 face7 face8 face9 face10 face11 face12 face13 face14 face15 face16 face17 face18 face19 face20 face21 face22 face23 face24 face25 face26 face27 face28 face29 face30 face31 face32 face33 face34 face35 face36 face37 face38 face39 face40 face41 face42 face43 face44 face45 face46 face47 face48 face49 face50 face51 face52 face53 face54 face55 face56 face57 face58 face59 face60 face61 face62 face63 face64 face65 face66 face67 face68 face69 face70 face71 face72 face73 face74 face75 face76 face77 face78 face79 face80 face81 face82 face83 face84 face85 face86 face87 face88 face89 face90 face91 face92 face93 face94 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 h49 h50 h51 h52 h53 h54 h55 h56 h57 h58 h59 h60 h61 h62 h63 h64 h65 h66 h67 h68 h69 h70 h71 h72 h73 h74 h75 h76 h77 h78 h79 h80 h81 h82 h83 h84 h85 h86 h87 h88 h89 h90 h91 h92 h93 h94 h95 h96 h97 h98 h99 h100 h101 h102 h103 h104 h105 h106 h107 h108 h109 h110 h111 h112 h113 h114 h115 h116 h117 h118 h119 h120 h121 h122 h123 h124 h125 h126 h127 h128 h129 h130 h131 h132 h133 h134 h135 h136 h137 h138 h139 h140 h141 h142 h143 h144 h145 h146 h147 h148 h149 h150 h151 h152 h153 h154 h155 h156 h157 h158 h159 h160 h161 h162 h163 h164 h165 h166 h167 h168 h169 h170 h171 h172 h173 h174 h175 h176 h177 h178 h179 h180 h181 h182 h183 h184 h185 h186 h187 h188 h189 h190 h191 h192
  omega
