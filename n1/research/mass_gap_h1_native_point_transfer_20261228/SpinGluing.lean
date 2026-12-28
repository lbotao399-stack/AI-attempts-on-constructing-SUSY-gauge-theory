import D4Bridge.PivotMove

/-! Descend three translated chart readings to the coefficient algebra over the full group. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate ENNReal Classical
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
variable {R : Subalgebra ℂ (Λ → ℂ)} {A : Λ →* Module.End ℂ V}
    (e : ∀ i j, regularPair R (fun g => B.matrix g (spinUnit i) j))
    (h : shearPolynomial B A)

include e h in
theorem glue_spin (v : V) (p : Module.Dual ℂ V) : (fun g => p (A g v)) ∈ R := by
  let a : Λ → ℂ := fun g => B.matrix g (spinUnit 0) 0
  let b : Λ → ℂ := fun g => B.matrix g (spinUnit 1) 0
  let c : Λ → ℂ := fun g => B.matrix g (spinUnit 0) 1
  let d : Λ → ℂ := fun g => B.matrix g (spinUnit 1) 1
  let starF := fun (f : Λ → ℂ) (g : Λ) => conj (f g)
  have det : a*d+c*(-b) = 1 := by
    funext g
    have u := B.proper g
    unfold unitSpin at u
    simp only [a,b,c,d,Pi.add_apply,Pi.mul_apply,Pi.neg_apply,Pi.one_apply]
    linear_combination u
  have bar : starF a*starF d+starF c*(-starF b) = 1 := by
    funext g
    simpa only [starF,Pi.add_apply,Pi.mul_apply,Pi.neg_apply,Pi.one_apply,map_add,map_mul,
      map_neg,map_one] using congrArg conj (congrFun det g)
  have r := shifted_pivot e h 1 v p
  simp only [one_mul] at r
  have s := shifted_pivot e h (weylLift B)⁻¹ v p
  simp only [move_pivot_second] at s
  have t := shifted_pivot e h (upperLift B 1) v p
  simp only [move_pivot_sum] at t
  have et : absPivot (a+c) = (a+c)*(starF a+starF c) := by
    funext g
    simp [absPivot,starF]
  have t' : validPivot R (fun g => p (A g v)) ((a+c)*(starF a+starF c)) := et ▸ (show validPivot R (fun g => p (A g v)) (absPivot (a+c)) from t)
  exact three_pivots (a := a) (x := c) (b := starF a) (y := starF c)
    (e 0 0).1 (e 0 1).2 (e 1 1).1 (R.neg_mem (e 1 0).1)
    (e 1 1).2 (R.neg_mem (e 1 0).2) det bar r s t'

#print axioms XuGap.NativeSchwartz.glue_spin
end XuGap.NativeSchwartz
