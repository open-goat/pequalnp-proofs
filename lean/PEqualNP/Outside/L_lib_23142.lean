import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_23142 :
    let graphs : List Nat := List.range 32768;
    let bits : List Nat := List.range 15;
    let weight : Nat → Nat := fun g => bits.countP g.testBit;
    let edge : Nat → Nat → Nat := fun i j => j * (j - 1) / 2 + i;
    let triangles : List Nat :=
      (List.range 6).flatMap (fun k =>
        (List.range k).flatMap (fun j =>
          (List.range j).map (fun i =>
            (1 <<< edge i j) ||| (1 <<< edge i k) ||| (1 <<< edge j k))));
    let triangle : Nat → Bool := fun g => triangles.any (fun t => g &&& t == t);
    let slice : Nat → Nat → Bool := fun r g =>
      decide (r < weight g) || (decide (weight g = r) && triangle g);
    let observation : Nat → Nat → Bool × Bool × Nat := fun mask g =>
      (slice 5 g, slice 6 g, mask &&& g);
    let correct : Nat → (Bool × Bool × Nat → Bool) → Prop := fun mask decode =>
      ∀ g ∈ graphs, 5 ≤ weight g → weight g ≤ 6 →
        decode (observation mask g) = triangle g;
    32767 ∈ graphs ∧ weight 32767 = 15 ∧ ∃ decode : Bool × Bool × Nat → Bool, correct 32767 decode := by
  decide +kernel
