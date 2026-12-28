import XuGap.MeasureOrbit
import XuGap.InnerBoost
import XuGap.TransferBand

/-!
# One transfer patch for a time-smoothed local measurement

There is no boost weight in this estimate. The spatial anticommutator
contributes the three halves, undoing a derivative loses one and a
compressed charge costs the square root of the energy.
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped SchwartzMap InnerProductSpace
namespace XuGap

theorem measurement_power {e τ : ℝ} (he : 0 < e) (ht : 0 < τ) :
    √e * τ^((3:ℝ)/2) = τ * e * √(τ/e) := by
  rw [Real.sqrt_div ht.le, show (3:ℝ)/2 = 1+1/2 by norm_num, Real.rpow_add ht,
    Real.rpow_one, ← Real.sqrt_eq_rpow, ← mul_div_assoc,
    eq_div_iff (Real.sqrt_pos.mpr he).ne']
  calc
    _ = τ * √e^2 * √τ := by ring
    _ = _ := by rw [Real.sq_sqrt he.le]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {D : Submodule ℂ H} {S : Superalgebra D} {g : Grading D}
  {P : ℝ → H →L[ℂ] H} {E K r R τ L : ℝ}
  {A : Momentum → H →L[ℂ] H} {p : EnergyCut (S.P 0) P} {he : 0 < E} {hr : 0 < r}
  (a : MeasurementOrbit g p he hr R K A) (w : WardCore S g)
  (h : RegularBand A) (b : TransferBand (r*E) A)
  (hk : 0 ≤ K) (hu : r*E ≤ 1) (z : ℂ)
include a w h b hk hu

theorem MeasurementOrbit.odd (ht : 0 < τ) (hl : 0 < L)
    {d : 𝓢(Momentum, ℂ)} (hd : ∀ k, d k ≠ 0 → ‖k‖ ≤ L) :
    ‖shellRead d τ (fun x => bandAct (S.scaledRealCut z p he hr) false (A x))‖ ≤
      oddPatchCost d (measurementCost z K R) L * τ^((3:ℝ)/2) := by
  let U := bandAct (S.scaledRealCut z p he hr) false
  have o := (restTransfer b.waves b.M b.bounded b.limit).map U
  have i := o.insert zero_lt_one le_rfl ht hl hd
  simp only [map_zero,add_zero] at i
  rw [i]
  have e := boost_volume zero_lt_one (mul_pos hl ht) 0
  rw [Real.one_rpow,one_mul,Real.one_rpow,one_mul,div_one,Real.mul_rpow hl.le ht.le] at e
  refine (shellRead_norm d τ (a.box hk hu z w h
    (boost_widths_pos zero_lt_one (mul_pos hl ht)))).trans_eq ?_
  rw [e,oddPatchCost]
  ring

theorem MeasurementOrbit.patch (ht : 0 < τ) (hl : 0 < L)
    {f d : 𝓢(Momentum, ℂ)}
    (hd : ∀ k, d k * (⟪k,(2:ℝ) • nullChart z⟫_ℝ : ℂ) = f k)
    (hs : ∀ k, d k ≠ 0 → ‖k‖ ≤ L) :
    ‖shellRead f τ A‖ ≤ 2 * spinCost z * oddPatchCost d (measurementCost z K R) L *
      (r*E) * √(τ/(r*E)) := by
  let Q := S.scaledRealCut z p he hr
  have hm : Q*Q + Q*Q = (2:ℂ) • (Q*Q) := (two_smul ℂ _).symm
  have hi := a.odd w h b hk hu z ht hl hs
  have hc : ‖bandAct Q true (shellRead d τ (fun x => bandAct Q false (A x)))‖ ≤
      2 * (spinCost z * √(r*E)) * (oddPatchCost d (measurementCost z K R) L *
        τ^((3:ℝ)/2)) :=
    (rotated_norm Q _ true).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (S.realCut_bound z p he hr) (by norm_num))
      hi (norm_nonneg _) (by have := spinCost_nonneg z; positivity))
  have t := (norm_add_le _ _).trans (add_le_add hc hc)
  rw [← h.read_mixed hm,
    norm_smul (2:ℂ) (shellRead d τ (fun x => translationAction (Q*Q) (A x))),
    Complex.norm_ofNat, shell_derivative_norm h (h.derivative hm) (a.deriv z) ht hd] at t
  have e := measurement_power (mul_pos hr he) ht
  apply le_of_mul_le_mul_left _ ht
  have m := congrArg (fun x => 2 * spinCost z * oddPatchCost d (measurementCost z K R) L * x) e
  dsimp only at m
  linarith

#print axioms XuGap.measurement_power
#print axioms XuGap.MeasurementOrbit.odd
#print axioms XuGap.MeasurementOrbit.patch

end XuGap
