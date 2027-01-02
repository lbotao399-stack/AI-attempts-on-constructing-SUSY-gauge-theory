import SeedAnnulus.Amplitudes

/-! Taylor control on the entire real interpolation. At the copied field allow the derivative drift of the transported or rooted row, preserving the chosen affine coefficient. -/
namespace XuGap.SeedAnnulus
noncomputable section
open scoped BigOperators

open Set
variable {L t : ℝ}

structure Segment (x y M : ℝ) where
  f : ℝ → ℝ
  v : ℝ → ℝ
  derivative : ∀ a ∈ Icc (0:ℝ) 1, HasDerivAt f (v a) a
  second : ∀ a ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ v a
  bound : ∀ a ∈ Icc (0:ℝ) 1, |deriv v a| ≤ M
  endpoint : f 1 = x
  tangent : f 0 + v 0 = y

theorem taylor {x y M : ℝ} (hm : 0 ≤ M) (p : Segment x y M) : |x-y| ≤ M := by
  have b (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) : ‖p.v a-p.v 0‖ ≤ M := by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le p.second
      (fun r hr => by rw [Real.norm_eq_abs]; exact p.bound r hr)
      (convex_Icc _ _) (left_mem_Icc.mpr zero_le_one) ha
    rw [sub_zero,Real.norm_eq_abs a,abs_of_nonneg ha.1] at h
    exact h.trans (mul_le_of_le_one_right hm ha.2)
  have d (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt (fun r => p.f r-r*p.v 0) (p.v a-p.v 0) (Icc 0 1) a := by
    have hh := (p.derivative a ha).sub ((hasDerivAt_id' a).mul_const (p.v 0))
    rw [one_mul] at hh
    exact hh.hasDerivWithinAt
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le d b (convex_Icc _ _)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simp only [Real.norm_eq_abs,sub_zero,abs_one,mul_one,zero_mul,one_mul,p.endpoint] at h
  rw [← p.tangent,add_comm,← sub_sub]
  exact h

theorem biased {x y z : ℝ} (p : Segment x y (L^2*t^2))
    (drift : |y-z| ≤ L^2*t^2) :
    |z-x| ≤ 2*L^2*t^2 := by
  rw [abs_sub_comm]
  exact (abs_sub_le _ y _).trans ((add_le_add (taylor (by positivity) p) drift).trans_eq (by ring))

end
end XuGap.SeedAnnulus
#print axioms XuGap.SeedAnnulus.Segment
#print axioms XuGap.SeedAnnulus.taylor
#print axioms XuGap.SeedAnnulus.biased
