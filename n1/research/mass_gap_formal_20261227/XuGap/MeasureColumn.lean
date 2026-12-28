import XuGap.LocalVariation

/-!
# Odd columns of a whole family of local observations, Xu D.2
-/
noncomputable section
open MeasureTheory Real
open scoped SchwartzMap InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {D : Submodule ℂ H} {S : Superalgebra D} {g : Grading D}
  {P : ℝ → H →L[ℂ] H} {E K r R : ℝ}

structure ReadingFamily (S : Superalgebra D) (g : Grading D) (r R K : ℝ) where
  read : Spatial → LocalReading S g r K
  localWard : ∀ z, ∀ x y, R < ‖y-x‖ → WardPair (read x) (read y) z
  strong : ∀ z, ∀ v : D, Continuous fun y => (oddDiff (S.spin z) (read y).act v : H)

variable (a : ReadingFamily S g r R K) (w : WardCore S g) (p : EnergyCut (S.P 0) P)
  (he : 0 < E) (hr : 0 < r) (hk : 0 ≤ K) (hu : r*E ≤ 1) (z : ℂ)

theorem ReadingFamily.cont (v : H) :
    Continuous fun y => (a.read y).column p he hr hk hu z v :=
  continuous_const.smul (a.strong z (p.core he.le v))

def ReadingFamily.oddBand : OddBand H R (variationCost z K) (variationCost z K) where
  A x := (a.read x).column p he hr hk hu z
  B x := (a.read x).column p he hr hk hu z
  contA := a.cont p he hr hk hu z
  contB := a.cont p he hr hk hu z
  boundA x := (a.read x).bound p he hr hk hu z
  boundB x := (a.read x).bound p he hr hk hu z
  locality x y h := w.inner_sum p he hr hk hu z (a.localWard z x y h)

def ReadingFamily.measured (y : Spatial) :=
  P E * (a.read y).column p he hr hk hu z

def measurementCost (z : ℂ) (K R : ℝ) :=
  oddConstant R (variationCost z K) (variationCost z K) spatialKernel

theorem ReadingFamily.measured_bound (y : Spatial) :
    ‖a.measured p he hr hk hu z y‖ ≤ variationCost z K :=
  (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (p.contract E he.le)).trans ((a.read y).bound p he hr hk hu z))

include w in
theorem ReadingFamily.box (hc : Continuous (a.measured p he hr hk hu z))
    {b : Fin 3 → ℝ} (hb : ∀ i, 0 < b i) :
    ‖∫ y, boxKernel spatialKernel b 0 y • a.measured p he hr hk hu z y‖ ≤
      measurementCost z K R * √(b 0 * b 1 * b 2) := by
  let A := a.oddBand w p he hr hk hu z
  have h := boxKernel_integrable spatialKernel hb 0
  have hi := spatial_smear_integrable h.1 hc (a.measured_bound p he hr hk hu z)
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
  intro v
  have hv := spatial_smear_integrable h.1 (A.contA v)
    (M := variationCost z K * ‖v‖) (fun y => (A.A y).le_of_opNorm_le (A.boundA y) v)
  have hi' := A.box spatialKernel hb 0 v
  have eq : (∫ y, boxKernel spatialKernel b 0 y • a.measured p he hr hk hu z y) v =
      P E (∫ y, boxKernel spatialKernel b 0 y • A.A y v) := by
    rw [ContinuousLinearMap.integral_apply hi,← (P E).integral_comp_comm hv]
    apply integral_congr_ae
    filter_upwards with y
    rw [map_smul]
    rfl
  rw [eq]
  exact ((P E).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (p.contract E he.le)).trans hi')

#print axioms XuGap.ReadingFamily.cont
#print axioms XuGap.ReadingFamily.measured_bound
#print axioms XuGap.ReadingFamily.box

end XuGap
