import TimeFrame

/-! # Antiperiodic signs at the two time reflection planes

At both boundaries the displacement from the cut to its reflection is
twice the displacement to the starting endpoint of the crossing hop.
At the lower boundary the reflected site lies one step past that endpoint.
-/

namespace Paper.Reflection
open YM.CF.Mir
noncomputable section
variable {N : ℕ+}

private theorem seam_val_add {n : ℕ} [NeZero n] (a b : ZMod n) :
    a.val + b.val = (a+b).val ∨ a.val + b.val = (a+b).val + n := by
  rcases lt_or_ge (a.val + b.val) n with h | h
  · exact Or.inl (ZMod.val_add_of_lt h).symm
  · exact Or.inr (ZMod.val_add_val_of_le h)

private theorem seam_interval {n : ℕ} [NeZero n] (hn : Even n) (z : ZMod n) :
    (0 < z.val ∧ z.val ≤ (z+z).val) ↔ 0 < z.val ∧ z.val < n/2 := by
  have hz := ZMod.val_lt z
  have ht := ZMod.val_lt (z+z)
  have h := seam_val_add z z
  obtain ⟨k, hk⟩ := hn
  omega

private theorem seam_interval_next {n : ℕ} [NeZero n] (hn : Even n) (z : ZMod n) :
    (0 < (z+1).val ∧ (z+1).val ≤ (z+z).val) ↔ 0 < z.val ∧ z.val < n/2 := by
  have hn' : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hz := ZMod.val_lt z
  have ht := ZMod.val_lt (z+z)
  have hs := ZMod.val_lt (z+1)
  have h := seam_val_add z z
  have h' := seam_val_add z 1
  obtain ⟨k, hk⟩ := hn
  rw [ZMod.val_one'' (show n ≠ 1 by omega)] at h'
  omega

theorem edging_mirror_time (cut x : Lattice N) :
    edging cut (mirrorCut cut) x = edgeF (x 3) (cut 3) (-2 - cut 3) := by
  unfold edging
  rw [Finset.prod_eq_single 3]
  · simp [mirrorCut]
  · intro i _ hi
    rw [edgeF, show mirrorCut cut i = cut i from if_neg hi, sub_self,
      ZMod.val_zero, if_neg (by omega)]
  · simp

/-- At time zero the forward hop starts one step earlier, at time N−1. -/
theorem seam_lower (cut : Lattice N) (hN : Even N.val) (x : Lattice N)
    (hx : (x 3).val = 0) :
    edging cut (mirrorCut cut) x * seamOrientation cut =
      (if (x - unitStep 3 : Lattice N) 3 = cut 3 then (-1 : ℂ) else 1) := by
  have hx' := (ZMod.val_eq_zero (x 3)).mp hx
  have hd : -2 - cut 3 - cut 3 = (x 3 - 1 - cut 3) + (x 3 - 1 - cut 3) := by
    rw [hx']
    ring
  have he : x 3 - cut 3 = (x 3 - 1 - cut 3) + 1 := by ring
  have hs : (x - unitStep 3 : Lattice N) 3 = cut 3 ↔ (x 3 - 1 - cut 3).val = 0 := by
    simp only [ZMod.val_eq_zero, sub_eq_zero, Pi.sub_apply, unitStep, Pi.single_eq_same]
  rw [edging_mirror_time, edgeF, hd, he, seamOrientation]
  simp only [seam_interval_next hN, hs]
  have hb := seam_val_add (x 3 - 1) 1
  have ha := seam_val_add (x 3 - 1 - cut 3) (cut 3)
  have hc := ZMod.val_lt (cut 3)
  have hz := ZMod.val_lt (x 3 - 1 - cut 3)
  have hn : 0 < N.val := N.property
  obtain ⟨k, hk⟩ := hN
  rw [sub_add_cancel, ZMod.val_one'' (show N.val ≠ 1 by omega)] at hb
  rw [sub_add_cancel] at ha
  split_ifs <;> norm_num <;> omega

/-- At the last positive time slice the backward term uses the opposite
spin projector. Its boundary multiplier is the negative hopping sign. -/
theorem seam_upper (cut : Lattice N) (hN : Even N.val) (x : Lattice N)
    (hx : (x 3).val = N.val/2 - 1) :
    edging cut (mirrorCut cut) x * seamOrientation cut =
      -(if x 3 = cut 3 then (-1 : ℂ) else 1) := by
  have ht : (x 3 + 1) + (x 3 + 1) = 0 := by
    have hn : 0 < N.val := N.property
    obtain ⟨k, hk⟩ := hN
    change N.val = k + k at hk
    have h : ((x 3).val + 1) + ((x 3).val + 1) = N.val := by omega
    have e := congrArg (fun n : ℕ => (n : ZMod N.val)) h
    simpa only [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val,
      ZMod.natCast_self] using e
  have hd : -2 - cut 3 - cut 3 = (x 3 - cut 3) + (x 3 - cut 3) := by
    calc
      _ = (x 3 - cut 3) + (x 3 - cut 3) - ((x 3 + 1) + (x 3 + 1)) := by ring
      _ = _ := by rw [ht, sub_zero]
  have hs : x 3 = cut 3 ↔ (x 3 - cut 3).val = 0 := by
    rw [ZMod.val_eq_zero, sub_eq_zero]
  rw [edging_mirror_time, edgeF, hd, seamOrientation]
  simp only [seam_interval hN, hs]
  have ha := seam_val_add (x 3 - cut 3) (cut 3)
  rw [sub_add_cancel] at ha
  have hc := ZMod.val_lt (cut 3)
  have hz := ZMod.val_lt (x 3 - cut 3)
  obtain ⟨k, hk⟩ := hN
  split_ifs <;> norm_num <;> omega

end
end Paper.Reflection
