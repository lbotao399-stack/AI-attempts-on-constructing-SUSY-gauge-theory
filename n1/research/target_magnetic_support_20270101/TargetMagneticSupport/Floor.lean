import TargetMagneticSupport.Schedule

/-! A reading of the cost at a nearby coupling can be used for the original floor. The error estimate uses the fine plaquette count. -/

namespace TargetMagneticSupport
open MeasureTheory Filter Paper TargetReconstruction
open scoped Topology
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
open TargetVacuumContinuation TargetReconstruction.Energy Set
variable (P : Schedules)

theorem single (l i j : ℕ) {y : ℝ} (hy : y ∈ Icc P.lo P.hi) (x a b d : ℝ)
    (A : Real.exp (-a) ≤ (P.F l i j y).re)
    (C : cost (P.n l i j) P.c x ≤ b)
    (mesh : |(P.b l i j y).re-x| * (2 * width (P.n l i j*2)) ≤ d) :
    Real.exp (-(a+b+d)) ≤ (P.FP l i j y).re := by
  rw [← Real.le_log_iff_exp_le (fp P _ _ _ hy)]
  have t := Real.log_le_log (Real.exp_pos _) A
  rw [Real.log_exp] at t
  linarith [relative P l i j hy x]

/-- Only the ratio has a moved reading. The A sample and the final P lower bound
refer to exactly the same real parameter, period, depth and vacuum subtraction. -/
theorem floor_of_prices (a b d : ℝ)
    (h : ∀ l i, ∀ᶠ j in atTop, ∃ y ∈ Icc P.lo P.hi, ∃ x : ℝ,
      Real.exp (-(a * P.family.V (i * P.k))) ≤ (P.F l (i * P.k) j y).re ∧
      cost (P.n l (i * P.k) j) P.c x ≤ b * P.family.V (i * P.k) ∧
      |(P.b l (i * P.k) j y).re-x| * (2 * width (P.n l (i * P.k) j * 2)) ≤
        d * P.family.V (i * P.k)) :
    ∃ A : ℝ, ∀ l i, ∀ᶠ j in atTop, ∃ y ∈ Icc P.lo P.hi,
      Real.exp (-(A * P.family.V (i * P.k))) ≤ (P.FP l (i * P.k) j y).re := by
  refine ⟨a+b+d,fun l i => ?_⟩
  filter_upwards [h l i] with j hj
  obtain ⟨y,hy,x,r,s,t⟩ := hj
  refine ⟨y,hy,?_⟩
  rw [add_mul,add_mul]
  exact single P _ _ _ hy x _ _ _ r s t

end
end TargetMagneticSupport

#print axioms TargetMagneticSupport.single
#print axioms TargetMagneticSupport.floor_of_prices
