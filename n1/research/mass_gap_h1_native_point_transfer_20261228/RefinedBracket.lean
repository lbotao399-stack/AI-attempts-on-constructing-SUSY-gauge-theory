import XuGap.PhysicalEvenShell
import XuGap.EvenBoost

/-! Recover the even patch estimate at a fixed transfer ratio. The two
odd estimates may start at different energies. Only their costs enter. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open Real
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {u : WeylPair} {e : GapScale}
    {D : ℝ → H →L[ℂ] H}

theorem refined_power {E s : ℝ} (he : 0 < E) (hs : 0 < s) (B : ℝ) :
    √E * (B * (s*E)^((7:ℝ)/2)) =
      s*E * (B * E^(3:ℝ) * s^((5:ℝ)/2)) := by
  rw [Real.mul_rpow hs.le he.le, show (7:ℝ)/2 = 1 + 5/2 by norm_num,
    Real.rpow_add hs,Real.rpow_one, show (1:ℝ)+5/2 = 3+1/2 by norm_num,
    Real.rpow_add he, ← Real.sqrt_eq_rpow]
  calc
    _ = √E^2 * (B * s * s^((5:ℝ)/2) * E^(3:ℝ)) := by ring
    _ = _ := by rw [Real.sq_sqrt he.le]; ring

theorem refined_divided {A : Momentum → H →L[ℂ] H} {P Q V : H →L[ℂ] H}
    {v : Momentum} {E s B : ℝ} (he : 0 < E) (hs : 0 < s)
    (a : RegularBand A) (hm : Q * V + V * Q = (2:ℂ) • P)
    (hp : ∀ x, HasLineDerivAt ℝ A (translationAction P (A x)) x v)
    (hq : ‖Q‖ ≤ 2*√E) (hv : ‖V‖ ≤ 2*√E)
    {g d : 𝓢(Momentum, ℂ)} (hd : ∀ k, d k * (⟪k,v⟫_ℝ : ℂ) = g k)
    (b : ‖shellRead d (s*E) (fun x => bandAct Q false (A x))‖ ≤ B * (s*E)^((7:ℝ)/2))
    (c : ‖shellRead d (s*E) (fun x => bandAct V false (A x))‖ ≤ B * (s*E)^((7:ℝ)/2)) :
    ‖shellRead g (s*E) A‖ ≤ 4 * B * E^(3:ℝ) * s^((5:ℝ)/2) := by
  have ht := mul_pos hs he
  have h := (norm_add_le _ _).trans
    (add_le_add (bandAct_bound hq true c) (bandAct_bound hv true b))
  rw [← a.read_mixed hm,
    norm_smul (2:ℂ) (shellRead d (s*E) (fun x => translationAction P (A x))),
    Complex.norm_ofNat, shell_derivative_norm a (a.derivative hm) hp ht hd,
    mul_assoc 4, refined_power he hs] at h
  apply le_of_mul_le_mul_left _ ht
  linarith

theorem refined_slice {g d : 𝓢(Momentum, ℂ)} (hu : spinRay u 0 = 1)
    (hd : ∀ k, d k * (⟪k,spinRay u⟫_ℝ : ℂ) = g k)
    {E s B : ℝ} (he : 0 < E) (hs : 0 < s)
    (b : ‖shellRead d (s*E) (sliceTranslate J e
      (variationSlice (Z.columnQ e u) D) E)‖ ≤ B * (s*E)^((7:ℝ)/2))
    (c : ‖shellRead d (s*E) (sliceTranslate J e
      (variationSlice (Z.columnBar e u) D) E)‖ ≤ B * (s*E)^((7:ℝ)/2)) :
    ‖shellRead g (s*E) (sliceTranslate J e D E)‖ ≤ 4 * B * E^(3:ℝ) * s^((5:ℝ)/2) := by
  rw [funext (slice_variation e (Z.column_exchange e u E).1
    (fun y => (Z.column_motion e u E y).1) (D := D))] at b
  rw [funext (slice_variation e (Z.column_exchange e u E).2
    (fun y => (Z.column_motion e u E y).2) (D := D))] at c
  exact refined_divided he hs (J.moving_regular _ (mul_pos he e.property.1).le _)
    (Z.column_mixed e u he) (J.column_slope e u D)
    (Z.column_bound e u he hu).1 (Z.column_bound e u he hu).2 hd b c

#print axioms XuGap.NativeSchwartz.refined_power
#print axioms XuGap.NativeSchwartz.refined_divided
#print axioms XuGap.NativeSchwartz.refined_slice
end XuGap.NativeSchwartz
