import XuGap.ActualU1PolarityConvergenceU01
import XuGap.ActualU1GaugeContinuityU01
import Mathlib.Analysis.NormedSpace.FunctionSeries
import Mathlib.Tactic.FunProp
set_option linter.unusedVariables false
namespace XuGap.ActualU1SourceWellDefinedU01
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators
open MeasureTheory
open ActualFiniteSU2OverlapU01 ActualU1GaugeContinuityU01
open ActualU1PolarityConvergenceU01

theorem adjColor_continuous (a b:Fin 3) : Continuous (fun U:SU2=>adjColor U a b) := by
  unfold adjColor
  exact continuous_const.mul (traceReal_continuous.comp
    ((continuous_const.mul fundamental_continuous).mul continuous_const |>.mul
      fundamental_continuous.matrix_conjTranspose))
theorem shift_continuous {n:ℕ} [NeZero n] (μ:Fin 4) :
    Continuous (fun U:Config n=>shift U μ) := by
  apply continuous_matrix
  intro i j
  unfold shift
  split
  · exact continuous_const.mul (Complex.continuous_ofReal.comp
      ((adjColor_continuous i.2.2 j.2.2).comp (continuous_apply (i.1,μ))))
  · exact continuous_const
theorem wilsonH_continuous {n:ℕ} [NeZero n] :
    Continuous (fun U:Config n=>wilsonH U) := by
  unfold wilsonH wilsonX wilsonLap wilsonDiff
  apply continuous_const.mul
  apply continuous_const.add
  apply continuous_finset_sum
  intro μ _
  exact (continuous_const.sub (continuous_const.smul
      ((shift_continuous μ).add (shift_continuous μ).matrix_conjTranspose))).add
    (continuous_const.mul (continuous_const.smul
      ((shift_continuous μ).sub (shift_continuous μ).matrix_conjTranspose)))

/-- Proof-only continuous extension. It changes no weighted integrand on the actual
collar support; outside the support the gauge factor is exactly zero. -/
def clippedSlack {n:ℕ} (H:ActualFiniteSU2OverlapU01.Op n) : ActualFiniteSU2OverlapU01.Op n :=
  Complex.ofReal ((1023/1024:ℝ) / max (1023/1024:ℝ) ‖slack H‖) • slack H

theorem clippedSlack_continuous {n:ℕ} : Continuous (clippedSlack (n:=n)) := by
  have hs : Continuous (slack (n:=n)) := by
    unfold slack
    fun_prop
  unfold clippedSlack
  apply Continuous.smul _ hs
  apply Complex.continuous_ofReal.comp
  apply continuous_const.div (continuous_const.max hs.norm)
  intro H
  exact ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_left _ _))

theorem clippedSlack_norm {n:ℕ} (H:ActualFiniteSU2OverlapU01.Op n) :
    ‖clippedSlack H‖≤1023/1024 := by
  unfold clippedSlack
  have hpos : 0<max (1023/1024:ℝ) ‖slack H‖ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    div_mul_eq_mul_div,div_le_iff₀ hpos]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)

theorem clippedSlack_eq {n:ℕ} (H:ActualFiniteSU2OverlapU01.Op n)
    (h:‖slack H‖≤1023/1024) : clippedSlack H=slack H := by
  simp [clippedSlack,max_eq_left h,show (1023/1024:ℝ)≠0 by norm_num]

def polarityExtension {n:ℕ} [NeZero n] (H:ActualFiniteSU2OverlapU01.Op n) :=
  ((1/16:ℂ) • H) * ∑' k : ℕ, (signCoeff k:ℂ) • (clippedSlack H)^k
theorem polarityExtension_continuous {n:ℕ} [NeZero n] : Continuous (polarityExtension (n:=n)) := by
  unfold polarityExtension
  apply (continuous_const.smul continuous_id).mul
  apply continuous_tsum (u:=fun k:ℕ => (1023/1024:ℝ)^k)
  · intro k
    exact continuous_const.smul (clippedSlack_continuous.pow k)
  · exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  · intro k H
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (signCoeff_nonneg k)]
    exact ((mul_le_of_le_one_left (norm_nonneg _) (signCoeff_le_one k)).trans
      (norm_pow_le _ _)).trans (pow_le_pow_left₀ (norm_nonneg _) (clippedSlack_norm H) _)

theorem polarityExtension_eq_actual {n:ℕ} [NeZero n] (β:ℝ) (U:Config n)
    (h:‖slack (wilsonH U)‖≤1023/1024) : polarityExtension (wilsonH U)=polarity (wilsonH U) := by
  unfold polarityExtension polarity
  rw [clippedSlack_eq _ h]

def majoranaExtension {n:ℕ} [NeZero n] (U:Config n) (m:ℝ) :=
  charge * ((m:ℂ) • 1 + ((1-m:ℝ):ℂ) •
    ((1/2:ℂ) • (1+chir*polarityExtension (wilsonH U))))

theorem majoranaExtension_continuous {n:ℕ} [NeZero n] (m:ℝ) :
    Continuous (fun U:Config n=>majoranaExtension U m) := by
  unfold majoranaExtension
  exact continuous_const.mul (continuous_const.add (continuous_const.smul
    (continuous_const.smul (continuous_const.add (continuous_const.mul
      (polarityExtension_continuous.comp wilsonH_continuous))))))
theorem majoranaExtension_eq_actual {n:ℕ} [NeZero n] (β m:ℝ) (U:Config n)
    (h:‖slack (wilsonH U)‖≤1023/1024) : majoranaExtension U m=majoranaMatrix U m := by
  simp [majoranaExtension,majoranaMatrix,massive,overlap,polarityExtension_eq_actual β U h]

theorem orderedWord_continuous {X : Type*} [TopologicalSpace X] (N k:ℕ)
    (A:X→Matrix (Fin N) (Fin N) ℂ) (f:X→Fin k→Fin N→ℂ)
    (hA:Continuous A) (hf:Continuous f) :
    Continuous (fun x=>orderedWord N k (A x) (f x)) := by
  unfold orderedWord
  split
  · split <;> exact continuous_const
  · split
    · apply Continuous.div_const
      apply continuous_finset_sum
      intro π _
      apply Continuous.mul
      · apply continuous_const.mul
        apply continuous_finset_prod
        intro j _
        exact (continuous_apply _).comp ((continuous_apply _).comp hf)
      · apply continuous_finset_prod
        intro j _
        exact (continuous_apply _).comp ((continuous_apply _).comp hA)
    · exact continuous_const

theorem actual_weighted_word_continuous {n:ℕ} [NeZero n] (β m:ℝ) (k:ℕ)
    (f:Config n→Fin k→Slot n→ℂ) (hf:Continuous f)
    (hSupport:∀ U:Config n, gaugeDensity β U≠0 → ‖slack (wilsonH U)‖≤1023/1024) :
    Continuous (fun U:Config n=>(gaugeDensity β U:ℂ)*fieldWord U m k (f U)) := by
  let A := fun U:Config n=>orderedMatrix (majoranaExtension U m)
  let F := fun U:Config n=>fun j i=>f U j ((slotOrder n).symm i)
  have hA : Continuous A := by
    apply continuous_matrix
    intro i j
    exact (continuous_apply _).comp ((continuous_apply _).comp (majoranaExtension_continuous m))
  have hF : Continuous F := by
    apply continuous_pi
    intro j
    apply continuous_pi
    intro i
    exact (continuous_apply _).comp ((continuous_apply _).comp hf)
  have he : (fun U:Config n=>(gaugeDensity β U:ℂ)*fieldWord U m k (f U)) =
      fun U=>(gaugeDensity β U:ℂ)*orderedWord (slotCount n) k (A U) (F U) := by
    funext U
    by_cases h:gaugeDensity β U=0
    · simp [h]
    · simp [A,F,fieldWord,majoranaExtension_eq_actual β m U (hSupport U h)]
  rw [he]
  exact (Complex.continuous_ofReal.comp (gaugeDensity_continuous β)).mul
    (orderedWord_continuous _ _ A F hA hF)

theorem actual_weighted_word_integrable {n:ℕ} [NeZero n] (β m:ℝ) (k:ℕ)
    (f:Config n→Fin k→Slot n→ℂ) (hf:Continuous f)
    (hSupport:∀ U:Config n, gaugeDensity β U≠0 → ‖slack (wilsonH U)‖≤1023/1024) :
    Integrable (fun U:Config n=>(gaugeDensity β U:ℂ)*fieldWord U m k (f U)) (linkMeasure n) := by
  letI : IsFiniteMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  exact (actual_weighted_word_continuous β m k f hf hSupport).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
theorem actual_weighted_word_integrable_on_support {n:ℕ} [NeZero n]
    (β m:ℝ) (k:ℕ) (f f':Config n→Fin k→Slot n→ℂ) (hf':Continuous f')
    (hEq:∀ U:Config n, gaugeDensity β U≠0 → f U=f' U)
    (hSupport:∀ U:Config n, gaugeDensity β U≠0 → ‖slack (wilsonH U)‖≤1023/1024) :
    Integrable (fun U:Config n=>(gaugeDensity β U:ℂ)*fieldWord U m k (f U)) (linkMeasure n) := by
  have he : (fun U:Config n=>(gaugeDensity β U:ℂ)*fieldWord U m k (f U)) =
      (fun U:Config n=>(gaugeDensity β U:ℂ)*fieldWord U m k (f' U)) := by
    funext U
    by_cases h:gaugeDensity β U=0
    · simp [h]
    · rw [hEq U h]
  rw [he]
  exact actual_weighted_word_integrable β m k f' hf' hSupport
#print axioms actual_weighted_word_integrable_on_support
#print axioms wilsonH_continuous
#print axioms clippedSlack_norm
#print axioms clippedSlack_eq
#print axioms polarityExtension_eq_actual
#print axioms polarityExtension_continuous
#print axioms majoranaExtension_eq_actual
#print axioms actual_weighted_word_continuous
#print axioms actual_weighted_word_integrable
end
end XuGap.ActualU1SourceWellDefinedU01

-- Explicit audit-only public helper reports; original proof bodies unchanged.
#print axioms XuGap.ActualU1SourceWellDefinedU01.adjColor_continuous
#print axioms XuGap.ActualU1SourceWellDefinedU01.clippedSlack_continuous
#print axioms XuGap.ActualU1SourceWellDefinedU01.majoranaExtension_continuous
#print axioms XuGap.ActualU1SourceWellDefinedU01.orderedWord_continuous
#print axioms XuGap.ActualU1SourceWellDefinedU01.shift_continuous
