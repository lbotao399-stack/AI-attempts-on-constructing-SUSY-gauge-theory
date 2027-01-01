import ChargeLimit.GreenTangent

/-! An unconstrained square chart for simultaneous boundary and stationary data has invertible derivative. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Bounds
variable (L : Bounds c) {X Y Z : Field N}

def boundaryMap (N : ℕ+) : Field N →L[ℝ] Field N := ContinuousLinearMap.id ℝ _ - project N

lemma boundary_eq (X : Field N) : boundaryMap N X = X - mask N X := rfl

def equations (c : SU2 → ℝ) (s : ℝ) (X : Field N) := boundaryMap N X + grad c s X

def jacobian (c : SU2 → ℝ) (s : ℝ) (X : Field N) := boundaryMap N + block c s X

lemma injective (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius) :
    Function.Injective (jacobian c s X) := by
  have h0 (Y : Field N) (e : jacobian c s X Y = 0) : Y = 0 := by
    change Y - mask N Y + block c s X Y = 0 at e
    have hb := congrArg (mask N) e
    rw [map_add,map_sub,mask_again,sub_self,zero_add,(block_free _ _).eq,map_zero] at hb
    rw [hb,add_zero] at e
    have hy : Free Y := by
      have he := sub_eq_zero.mp e
      rw [he]
      exact masked _
    exact L.block_injective hs hx hy free_zero (hb.trans (map_zero _).symm)
  intro Y Z h
  exact sub_eq_zero.mp (h0 (Y-Z) (by rw [map_sub,h,sub_self]))

def iso (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius) : Field N ≃L[ℝ] Field N :=
  (LinearEquiv.ofInjectiveEndo (jacobian c s X).toLinearMap (L.injective hs hx)).toContinuousLinearEquiv

lemma jacobian_at (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius) :
    HasFDerivAt (equations c s) (L.iso hs hx : Field N →L[ℝ] Field N) X :=
  (boundaryMap N).hasFDerivAt.add (L.ready hs hx).derivative

lemma solves (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.margin) :
    equations c s (L.actual s X) = boundaryMap N X := by
  rw [equations,L.euler hs hx,add_zero,actual,map_add,boundary_eq (L.solve _ _),
    (L.solve_free hs (L.room hx)).eq,sub_self,add_zero]

end Bounds

end ChargeLimit.Chart
