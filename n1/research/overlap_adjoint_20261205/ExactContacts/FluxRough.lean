import ExactContacts.FluxPrice

/-! # The probability of any rough plaquette in a specified window of either law -/

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open MeasureTheory Filter Topology
open LatticeGap LatticeGap.Xi LatticeMove LatticeDag.Exchange
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.NativePTransitions947 XuGap.NativePTransitionCocycle947
open XuGap.NativePSU2947 XuGap.MagneticGrid
open XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open ExactContacts.Marked ExactContacts.Curvature
namespace ExactContacts.FluxShift

variable {n : ℕ} [NeZero n]

open scoped Matrix.L2OpNorm
open XuGap.ActualU1GaugeContinuityU01

def rough (P : Bool) (s : Finset (Site n)) (t : ℝ) : Set (Config n) :=
  {A | ∃ x ∈ s, ∃ i j : Fin 4, i < j ∧ t ≤ ‖1 - Curvature.face P A x i j‖}

theorem rough_closed (P : Bool) (s : Finset (Site n)) (t : ℝ) :
    IsClosed (rough P s t) := by
  simp only [rough,Set.setOf_exists,Set.setOf_and]
  refine isClosed_iUnion_of_finite fun x => IsClosed.inter isClosed_const <|
    isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j => ?_
  refine IsClosed.inter (isClosed_const) (isClosed_le continuous_const ?_)
  apply Continuous.norm
  refine continuous_const.sub ?_
  cases P
  · exact plaquette_continuous _ _ _
  exact (plaquette_continuous _ _ _).comp LatticeDag.Periodic.lift_continuous

theorem rough_cost {P : Bool} {s : Finset (Site n)} {t : ℝ} (ht : 0 ≤ t)
    {A : Config n} (h : A ∈ rough P s t) : t^2 ≤ 2 * window P s A := by
  obtain ⟨x,hx,i,j,p,e⟩ := h
  exact (pow_le_pow_left₀ ht e 2).trans ((local_face P x A p).trans
    (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f:=fun y => localDeficit P y A) (fun y _ => local_nonneg P y A) hx)
        (by norm_num)))

theorem rough_integral (b : Geometry) (P : Bool) (β : ℝ) (s : Finset (Site b.n))
    {t : ℝ} (ht : 0 ≤ t) :
    t^2 * (∫ A in rough P s t, Curvature.weight P β A ∂linkMeasure b.n) ≤
      2 * ∫ A, window P s A * Curvature.weight P β A ∂linkMeasure b.n := by
  rw [←integral_const_mul,←integral_const_mul]
  have w := (window_integrable b P β s).const_mul 2
  refine le_trans ?_ (setIntegral_le_integral (s:=rough P s t) w
    (ae_of_all _ fun A => mul_nonneg (by norm_num)
      (mul_nonneg (window_nonneg P s A) (Curvature.weight_nonneg P β A))))
  apply setIntegral_mono_on ((Curvature.weight_int b P β).const_mul (t^2)).integrableOn
    w.integrableOn (rough_closed _ _ _).measurableSet
  intro A h
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (rough_cost ht h) (Curvature.weight_nonneg P β A)

theorem rough_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ N, ∀ b : Geometry, N ≤ b.n →
    ∀ β : ℝ, 1 ≤ β → β ≤ (b.n:ℝ)^2 → ∀ (P : Bool) (s : Finset (Site b.n)) (t : ℝ), 0 < t →
    (∫ A in rough P s t, Curvature.weight P β A ∂linkMeasure b.n) / mass P b.n β ≤
      C * (s.card / (β * t^2)) := by
  obtain ⟨_,C,_,p,N,q⟩ := window_range
  refine ⟨2*C,by positivity,N,?_⟩
  intro b k β l u P s t j
  have r := (q b k β l u P s).2
  have a := rough_integral b P β s j.le
  have y : 0 < β := zero_lt_one.trans_le l
  rw [←mul_div_assoc,div_le_div_iff₀ (Curvature.positive b P y.le) (by positivity)]
  linarith only [r,mul_le_mul_of_nonneg_left a y.le]

end ExactContacts.FluxShift
