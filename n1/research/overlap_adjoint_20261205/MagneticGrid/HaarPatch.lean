import MatrixBand

/-!
# Strict lower bound on the actual product SU(2) Haar law

The lower bound below retains the exact Haar mass at the fixed
terminal period. Smoothness of the original marginal is unnecessary.
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open MeasureTheory
open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01
variable {n : ℕ}

def linkBall (V : SU2) (r : ℝ) : Set SU2 :=
  {U | ‖fundamental U - fundamental V‖ < r}

def patch (V : Config n) (r : ℝ) : Set (Config n) :=
  Set.univ.pi (fun i => linkBall (V i) r)

theorem linkBall_open (V : SU2) (r : ℝ) : IsOpen (linkBall V r) := by
  have c : Continuous fundamental := continuous_subtype_val.comp continuous_subtype_val
  exact isOpen_lt ((c.sub continuous_const).norm) continuous_const

theorem patch_mem (U V : Config n) (r : ℝ) :
    U ∈ patch V r ↔ ∀ i : Link n, ‖fundamental (U i) - fundamental (V i)‖ < r := by
  simp [patch,Set.mem_pi,linkBall]

theorem patch_measurable (V : Config n) (r : ℝ) : MeasurableSet (patch V r) := by
  apply MeasurableSet.univ_pi
  intro i
  exact (linkBall_open (V i) r).measurableSet

theorem patch_mass (V : Config n) (r : ℝ) :
    (linkMeasure n).real (patch V r) =
      ∏ i : Link n, gaugeHaar.real (linkBall (V i) r) := by
  rw [measureReal_def,linkMeasure,patch,Measure.pi_pi,ENNReal.toReal_prod]
  rfl

theorem patch_positive (V : Config n) {r : ℝ} (hr : 0 < r) :
    0 < (linkMeasure n).real (patch V r) := by
  rw [patch_mass]
  apply Finset.prod_pos
  intro i _
  have p : (linkBall (V i) r).Nonempty :=
    ⟨V i, by simp [linkBall,hr]⟩
  exact ENNReal.toReal_pos ((linkBall_open _ _).measure_pos gaugeHaar p).ne'
    (measure_ne_top gaugeHaar _)

theorem patch_integral (V : Config n) (r b : ℝ) (f : Config n → ℝ)
    (integrable : Integrable f (linkMeasure n)) (pos : ∀ U, 0 ≤ f U)
    (margin : ∀ U ∈ patch V r, b ≤ f U) :
    (linkMeasure n).real (patch V r)*b ≤ ∫ U, f U ∂linkMeasure n := by
  letI : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  have h := setIntegral_mono_on (μ := linkMeasure n) (f := fun _ => b)
    (integrable_const b).integrableOn integrable.integrableOn (patch_measurable V r) margin
  rw [setIntegral_const,smul_eq_mul] at h
  exact h.trans (setIntegral_le_integral integrable (Filter.Eventually.of_forall pos))

theorem patch_quotient (V : Config n) {r b D Z : ℝ} (hr : 0 < r) (hb : 0 < b)
    (z : 0 < Z) (upper : Z ≤ D) (f : Config n → ℝ)
    (integrable : Integrable f (linkMeasure n)) (pos : ∀ U, 0 ≤ f U)
    (margin : ∀ U ∈ patch V r, b ≤ f U) :
    0 < (linkMeasure n).real (patch V r)*b / D ∧
    (linkMeasure n).real (patch V r)*b / D ≤ (∫ U, f U ∂linkMeasure n) / Z := by
  have p := mul_pos (patch_positive V hr) hb
  exact ⟨div_pos p (z.trans_le upper), (div_le_div_of_nonneg_left p.le z upper).trans
    (div_le_div_of_nonneg_right (patch_integral V r b f integrable pos margin) z.le)⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.linkBall_open
#print axioms XuGap.MagneticGrid.patch_mem
#print axioms XuGap.MagneticGrid.patch_measurable
#print axioms XuGap.MagneticGrid.patch_mass
#print axioms XuGap.MagneticGrid.patch_positive
#print axioms XuGap.MagneticGrid.patch_integral
#print axioms XuGap.MagneticGrid.patch_quotient
