import TraceMirror

/-! # Reflection of antiperiodic hopping on the gluino lattice

The seam labels the starting endpoint of a positive link. At time
reflection its coordinate is −2−c, including the offset of the endpoint.
-/
namespace Paper.Reflection
open Matrix
noncomputable section
variable {N : ℕ+}

def mirrorCut (c : Lattice N) : Lattice N :=
  fun i => if i = 3 then -2 - c i else c i

def mirrorEquiv (N : ℕ+) : Equiv.Perm (Lattice N) :=
  ⟨coarseMirror,coarseMirror,coarseMirror_twice,coarseMirror_twice⟩

private theorem inverse_color (g : SU2) : adjoint g⁻¹ = star (adjoint g) := by
  have h : adjoint g * adjoint g⁻¹ = 1 := by
    rw [← adjoint_mul,mul_inv_cancel,adjoint_one]
  calc
    _ = star (adjoint g) * (adjoint g * adjoint g⁻¹) := by
      rw [← mul_assoc,mem_unitaryGroup_iff'.mp (adjoint_unitary g),one_mul]
    _ = _ := by rw [h,mul_one]

theorem mirror_hopping (c : Lattice N) (U : GaugeField N) (i : Fin 4)
    (x y : Lattice N) (s t : Fin 4) (a b : Fin 3) :
    hopping (mirrorCut c) (mirrorLinks U) i (coarseMirror x,s,a) (coarseMirror y,t,b) =
    (if i=3 then star (hopping c U i) else hopping c U i) (x,s,a) (y,t,b) := by
  have hinj : Function.Injective (coarseMirror (N:=N)) :=
    (show Function.Involutive (coarseMirror (N:=N)) from coarseMirror_twice).injective
  by_cases hi : i = 3
  · subst i
    have he : coarseMirror x + unitStep 3 = coarseMirror y ↔ y + unitStep 3 = x := by
      have hx : coarseMirror (y + unitStep 3) = coarseMirror x ↔ y + unitStep 3 = x := hinj.eq_iff
      rw [← hx,coarseMirror_step_time]
      exact ⟨fun h => sub_eq_iff_eq_add.mpr h.symm,fun h => (sub_eq_iff_eq_add.mp h).symm⟩
    rw [if_pos rfl,Matrix.star_apply]
    simp only [hopping,Matrix.of_apply,he]
    by_cases hy : y + unitStep 3 = x
    · have hc : coarseMirror x 3 = mirrorCut c 3 ↔ y 3 = c 3 := by
        rw [← hy]
        simp only [coarseMirror,if_true,Pi.add_apply,unitStep,Pi.single_eq_same,mirrorCut]
        rw [show (-1:ZMod N.val) - (y 3 + 1) = -2 - y 3 by ring,sub_right_inj]
      simp only [if_pos hy,hc]
      have hl : mirrorLinks U (coarseMirror x,3) = (U (y,3))⁻¹ := by
        simp only [mirrorLinks,if_true,he.mpr hy,coarseMirror_twice]
      rw [hl,inverse_color,Matrix.star_apply]
      by_cases e : s=t
      · subst t
        by_cases hy' : y 3 = c 3 <;> simp [hy']
      simp [e,Ne.symm e]
    rw [if_neg hy,if_neg hy,star_zero]
  rw [if_neg hi]
  have he : coarseMirror x + unitStep i = coarseMirror y ↔ x + unitStep i = y := by
    rw [← coarseMirror_step_space x hi,hinj.eq_iff]
  have hx : coarseMirror x i = x i := if_neg hi
  have hc : mirrorCut c i = c i := if_neg hi
  simp only [hopping,Matrix.of_apply,he,hx,hc,mirrorLinks,if_neg hi,coarseMirror_twice]

end
end Paper.Reflection
