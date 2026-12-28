import Mathlib
namespace XuGap.NativeCovariantEdgeTaylor947
noncomputable section
open MeasureTheory intervalIntegral Set
open scoped Interval
variable {R:Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

omit [CompleteSpace R] in
/-- True one-edge estimate from the parallel-transport integral
equation. The unitary bound and continuous generator are explicit
properties of the native smooth reference link. -/
theorem transport_displacement (A U:ℝ→R) (h M:ℝ) (_hh:0≤h) (hM:0≤M)
    (_hAc:Continuous A) (_hUc:Continuous U)
    (hU:∀ t∈Icc 0 h,‖U t‖≤1)
    (hA:∀ t∈Icc 0 h,‖A t‖≤M)
    (hODE:∀ t∈Icc 0 h,U t-1=intervalIntegral (fun s=>A s*U s) 0 t volume) (t:ℝ) (ht:t∈Icc 0 h):
    ‖U t-1‖≤M*t := by
  rw [hODE t ht]
  have hb : ∀ s∈uIoc 0 t,‖A s*U s‖≤M := by
    intro s hs
    rw [uIoc_of_le ht.1] at hs
    have hs' : s∈Icc 0 h:=⟨hs.1.le,hs.2.trans ht.2⟩
    exact (norm_mul_le _ _).trans ((mul_le_mul (hA s hs') (hU s hs') (norm_nonneg _) hM).trans_eq (mul_one _))
  have h:=intervalIntegral.norm_integral_le_of_norm_le_const hb
  simpa [abs_of_nonneg ht.1,mul_comm] using h

/-- First-degree frozen connection Taylor for a single genuine
transport segment. The actual generator may vary along the edge;
distance to the path anchor is already accounted for by eta. -/
theorem transport_edge_taylor (A U:ℝ→R) (A0:R) (h M η:ℝ) (hh:0≤h) (hM:0≤M) (_hη:0≤η)
    (hAc:Continuous A) (hUc:Continuous U)
    (hU:∀ t∈Icc 0 h,‖U t‖≤1)
    (hA:∀ t∈Icc 0 h,‖A t‖≤M) (hAt:∀ t∈Icc 0 h,‖A t-A0‖≤η)
    (hODE:∀ t∈Icc 0 h,U t-1=intervalIntegral (fun s=>A s*U s) 0 t volume) :
    ‖U h-1-h • A0‖≤h*(M^2*h+η) := by
  rw [hODE h ⟨hh,le_rfl⟩]
  have hconst : (intervalIntegral (fun _:ℝ=>A0) 0 h volume)=h • A0 := by simp
  rw [←hconst,←intervalIntegral.integral_sub ((hAc.mul hUc).intervalIntegrable 0 h) (continuous_const.intervalIntegrable 0 h)]
  have hb : ∀ s∈uIoc 0 h,‖A s*U s-A0‖≤M^2*h+η := by
    intro s hs
    rw [uIoc_of_le hh] at hs
    have hs' : s∈Icc 0 h:=⟨hs.1.le,hs.2⟩
    have he : A s*U s-A0=A s*(U s-1)+(A s-A0):=by noncomm_ring
    rw [he]
    have hd:=transport_displacement A U h M hh hM hAc hUc hU hA hODE s hs'
    calc
      _≤‖A s*(U s-1)‖+‖A s-A0‖:=norm_add_le _ _
      _≤‖A s‖*‖U s-1‖+η:=add_le_add (norm_mul_le _ _) (hAt s hs')
      _≤M*(M*s)+η:=add_le_add_right (mul_le_mul (hA s hs') hd (norm_nonneg _) hM) _
      _≤M^2*h+η:=by
        rw [←mul_assoc,←pow_two]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hs'.2 (sq_nonneg _)) _
  have hI:=intervalIntegral.norm_integral_le_of_norm_le_const hb
  simpa [abs_of_nonneg hh,mul_comm] using hI

/-- The ordinary ODE of smooth transport gives exactly the integral
equation used by both estimates; no finite-dimensional exponential
substitution or logarithmic linearization is needed. -/
theorem transport_integral_equation (A U:ℝ→R) (h:ℝ) (_hh:0≤h)
    (hAc:Continuous A) (hUc:Continuous U) (hU0:U 0=1)
    (hD:∀ t∈Icc 0 h,HasDerivAt U (A t*U t) t) :
    ∀ t∈Icc 0 h,U t-1=intervalIntegral (fun s=>A s*U s) 0 t volume := by
  intro t ht
  rw [←hU0]
  symm
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs=>hD s (by
    rw [uIcc_of_le ht.1] at hs
    exact ⟨hs.1,hs.2.trans ht.2⟩)) ((hAc.mul hUc).intervalIntegrable _ _)

end
end XuGap.NativeCovariantEdgeTaylor947
#print axioms XuGap.NativeCovariantEdgeTaylor947.transport_displacement
#print axioms XuGap.NativeCovariantEdgeTaylor947.transport_edge_taylor
#print axioms XuGap.NativeCovariantEdgeTaylor947.transport_integral_equation
