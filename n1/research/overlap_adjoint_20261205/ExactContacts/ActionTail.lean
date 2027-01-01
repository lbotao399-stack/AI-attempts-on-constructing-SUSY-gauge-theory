import ExactContacts.ColdTilt

/-!
# Exponential tilt on every measurable subdomain of the link space
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeGap LatticeGap.Xi ExactContacts.Marked ExactContacts.Radial
namespace ExactContacts.Curvature

variable {n : ℕ} [NeZero n] {β t c C : ℝ}

variable {q L M : ℝ} {P : Bool} {s : Set (Config n)}

theorem tilt_tail (a : MeasurableSet s)
    (w : ∀ U ∈ s, 0 ≤ M*(n:ℝ)^4 + t*deficit P U)
    (h : (∫ U, Real.exp (t * deficit P U) * bare P β U ∂linkMeasure n) ≤
        scale n β * q^(n^4)) :
    (∫ U in s, bare P β U ∂linkMeasure n) ≤ scale n β * (Real.exp M*q)^(n^4) := by
  let G := fun U : Config n => Real.exp (t*deficit P U) * bare P β U
  have i : Integrable G (linkMeasure n) := by
    unfold G
    simp only [bare_shift]
    exact (bare_int P _).const_mul _
  have d : ∀ U, 0 ≤ G U := fun U => mul_nonneg (Real.exp_pos _).le (bare_nonneg _ _ _)
  apply (setIntegral_mono_on (bare_int P β).integrableOn
    (i.const_mul (Real.exp M^(n^4))).integrableOn a ?_).trans
  · rw [integral_const_mul,mul_pow]
    apply (mul_le_mul_of_nonneg_left ((setIntegral_le_integral i (.of_forall d)).trans h)
      (by positivity : 0 ≤ Real.exp M^(n^4))).trans_eq
    ring
  intro U e
  rw [show G U = _ from rfl,←mul_assoc,←Real.exp_nat_mul,←Real.exp_add]
  apply le_mul_of_one_le_left (bare_nonneg _ _ _) (Real.one_le_exp ?_)
  push_cast
  rw [mul_comm]
  exact w U e

theorem high_tail (a : MeasurableSet s) (p : 0 ≤ β) (k : β ≤ (n:ℝ)^2)
    (w : ∀ U ∈ s, 2*M*(n:ℝ)^4 ≤ β*deficit P U) :
    (∫ U in s, bare P β U ∂linkMeasure n) ≤
      scale n β * (Real.exp (-M)*upperCost)^(n^4) := by
  apply tilt_tail a _ (warm P n p k)
  intro U e
  linarith only [w U e]

theorem low_tail (a : MeasurableSet s) (p : 1 ≤ β) (k : β ≤ (n:ℝ)^2)
    (l : 1 ≤ L) (n₀ : L ≤ 2^n)
    (w : ∀ U ∈ s, β*deficit P U ≤ 1/(2*L^2)*(n:ℝ)^4) :
    (∫ U in s, bare P β U ∂linkMeasure n) ≤
      scale n β * (Real.exp 1*(gaugeCost 4 * L⁻¹^9))^(n^4) := by
  apply tilt_tail a _ (cold P (zero_le_one.trans p) k l n₀)
  intro U e
  have b := w U e
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at b
  have g : (L^2-1)*(β+1) ≤ L^2*(2*β) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (sq_nonneg _)
  linarith only [b,mul_le_mul_of_nonneg_right g (deficit_nonneg P U)]

end ExactContacts.Curvature
