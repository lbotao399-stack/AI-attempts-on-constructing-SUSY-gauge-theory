import PlaneTransfer

/-! # The two temporal links across the reflection planes

Each blocked link has one fine edge on each side. In the lower crossing
the reflected edge occurs first, in the upper crossing it occurs last.
-/

namespace Paper.Reflection
noncomputable section
variable {N : ℕ+}

theorem coarseMirror_lower (x : Lattice N) (hx : (x 3).val = 0) :
    coarseMirror x = x - unitStep 3 := by
  have h0 := (ZMod.val_eq_zero (x 3)).mp hx
  funext i
  by_cases hi : i = 3 <;> simp [coarseMirror, unitStep, hi, h0]

theorem coarseMirror_upper (hN : Even N.val) (x : Lattice N)
    (hx : (x 3).val = N.val/2 - 1) :
    coarseMirror x = x + unitStep 3 := by
  funext i
  by_cases hi : i = 3
  · subst i
    obtain ⟨k, hk⟩ := hN
    have hn : 0 < N.val := N.property
    have hl : (x 3).val + 1 < N.val := by omega
    have hv := ZMod.val_natCast_of_lt hl
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val] at hv
    apply ZMod.val_injective N.val
    rw [coarseMirror_val]
    simp only [Pi.add_apply, unitStep, Pi.single_eq_same, hv]
    omega
  · simp [coarseMirror, unitStep, hi]

variable (G X Y : GaugeField (N*2))

private theorem splice_reflected_time (y : Lattice (N*2))
    (hy : (y,3) ∈ positiveEdges N) :
    splice G X Y (fineMirror (y + unitStep 3),3) = (Y (y,3))⁻¹ := by
  have he := congrFun (splice_mirror G X Y) (y,3)
  simp only [mirrorFineLinks, if_true, splice_positive G Y X hy] at he
  simpa only [inv_inv] using congrArg (fun g : SU2 => g⁻¹) he

theorem fermionLinks_lower (x : Lattice N) (hx : (x 3).val = 0) :
    fermionLinks (splice G X Y) (x - unitStep 3,3) =
      (Y (fineSite x - unitStep 3,3))⁻¹ * X (fineSite x - unitStep 3,3) := by
  have ht : (fineSite x - unitStep 3 : Lattice (N*2)) 3 = 0 := by
    simp only [Pi.sub_apply,fineSite,unitStep,Pi.single_eq_same,hx,mul_zero,zero_add,
      Nat.cast_one,sub_self]
  have hp : (fineSite x - unitStep 3,3) ∈ positiveEdges N := by
    simp only [mem_positiveEdges, if_true, ht, ZMod.val_zero]
    exact N.property
  have he := splice_reflected_time G X Y _ hp
  rw [sub_add_cancel, ← fineSite_coarseMirror, coarseMirror_lower x hx] at he
  have hs : fineSite (x - unitStep 3) + unitStep 3 = fineSite x - unitStep 3 := by
    rw [eq_sub_iff_add_eq, ← site_twice, sub_add_cancel]
  simp only [fermionLinks, hs, he, splice_positive G X Y hp]

theorem fermionLinks_upper (hN : Even N.val) (x : Lattice N)
    (hx : (x 3).val = N.val/2 - 1) :
    fermionLinks (splice G X Y) (x,3) =
      X (fineSite x,3) * (Y (fineSite x,3))⁻¹ := by
  have hp : (fineSite x,3) ∈ positiveEdges N := by
    have hn : 0 < N.val := N.property
    obtain ⟨k, hk⟩ := hN
    have ht : (fineSite x 3).val = 2*(x 3).val+1 := by
      apply ZMod.val_natCast_of_lt
      change 2*(x 3).val+1 < N.val*2
      omega
    simp only [mem_positiveEdges, if_true, ht]
    omega
  have he := splice_reflected_time G X Y _ hp
  rw [fineMirror_step_time, ← fineSite_coarseMirror, coarseMirror_upper hN x hx,
    site_twice, add_sub_cancel_right] at he
  simp only [fermionLinks, he, splice_positive G X Y hp]

end
end Paper.Reflection
