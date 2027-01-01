import ExactContacts.GaugeAction

/-!
# A single free Haar edge of the interacting law
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

variable (x : Site n) (μ : Fin 4)

def atSiteGauge (x : Site n) (u : SU2) : Site n → SU2 := Pi.mulSingle x u

theorem leaf_action (d : advance x μ ≠ x) (u : SU2) (A : Config n) :
    gaugeMove (atSiteGauge x u) A (x,μ) = u * A (x,μ) := by
  simp [gaugeMove,atSiteGauge,Pi.mulSingle_eq_of_ne d]

theorem away_action {y : Site n} (e : y ≠ x) (d : advance y μ ≠ x) (u : SU2) (A : Config n) :
    gaugeMove (atSiteGauge x u) A (y,μ) = A (y,μ) := by
  simp [gaugeMove,atSiteGauge,Pi.mulSingle_eq_of_ne d,Pi.mulSingle_eq_of_ne e]

def onLink (x : Site n) (μ : Fin 4) (E : Set SU2) : Set (Config n) := {A | A (x,μ) ∈ E}

omit [NeZero n] in
theorem onLink_meas {E : Set SU2} (m : MeasurableSet E) : MeasurableSet (onLink x μ E) :=
  (measurable_pi_apply _ m)

open scoped Classical

theorem edge_average (d : advance x μ ≠ x) {E : Set SU2} (m : MeasurableSet E)
    (f : Config n → ℝ) (a : Integrable f (linkMeasure n))
    (v : ∀ u A, f (gaugeMove (atSiteGauge x u) A) = f A) :
    ∫ A in onLink x μ E, f A ∂linkMeasure n = gaugeHaar.real E * ∫ A, f A ∂linkMeasure n := by
  letI : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  let T : Set (Config n × SU2) := {z | z.2 * z.1 (x,μ) ∈ E}
  let H := fun (A : Config n) (u : SU2) => T.indicator (fun z => f z.1) (A,u)
  have b : Integrable (Function.uncurry H) ((linkMeasure n).prod gaugeHaar) := by
    have k : MeasurableSet T := (measurable_snd.mul
      ((measurable_pi_apply (x,μ)).comp measurable_fst)) m
    have i : Integrable (fun z : Config n × SU2 => f z.1) ((linkMeasure n).prod gaugeHaar) := by
      simpa only [mul_one] using a.mul_prod (integrable_const (μ:=gaugeHaar) (1:ℝ))
    exact i.indicator k
  have h (u : SU2) : (∫ A, H A u ∂linkMeasure n) =
      ∫ A in onLink x μ E, f A ∂linkMeasure n := by
    conv_rhs =>
      rw [← integral_indicator (onLink_meas x μ m),
        ← (gauge_move_preserving (atSiteGauge x u)).integral_comp']
    refine integral_congr_ae (.of_forall fun A => ?_)
    simp only [H,T,Set.indicator_apply,Set.mem_setOf_eq,gaugeEquiv_apply,onLink,leaf_action x μ d,v]
  have k (A : Config n) : (∫ u, H A u ∂gaugeHaar) = gaugeHaar.real E * f A := by
    change (∫ u, ((fun s : SU2 => s * A (x,μ)) ⁻¹' E).indicator
      (fun _ => f A) u ∂gaugeHaar) = _
    rw [integral_indicator ((measurable_mul_const _) m),setIntegral_const,smul_eq_mul,
      measureReal_def,measure_preimage_mul_right]
    rfl
  have w := integral_integral_swap b
  simp_rw [h,k] at w
  simpa only [integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul] using w.symm

end ExactContacts.Marked
