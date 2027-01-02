import ExactContacts.ScatterSize

/-!
# Matching upper control from the mean of the Wilson action
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

open Curvature
attribute [local instance] Radial.linkProb

theorem scatter_cost (U : Config n) (x : Site n) :
    scatter U x 0 1 ≤ 8*(siteAction x U + siteAction (retreat x 1) U +
      (siteAction (retreat x 0) U + siteAction (retreat (retreat x 0) 1) U)) := by
  have h (y : Site n) : ExactContacts.face U y 0 1 ≤ 8*siteAction y U := by
    have q := ordered_bound U y (show (0 : Fin 4) < 1 by decide)
    have t : ‖1-plaquette U y 0 1‖^2 = 2-traceReal (plaquette U y 0 1) := face_sq false _ _ _ _
    unfold ExactContacts.face
    linarith only [q,t,sq_nonneg (2-traceReal (plaquette U y 0 1))]
  calc
    _ ≤ fourFaces U x 0 1 := by
      rw [four_decomposition]
      exact le_add_of_nonneg_left (by positivity)
    _ ≤ _ := by
      rw [fourFaces,mul_add,mul_add,mul_add]
      exact add_le_add (add_le_add (h _) (h _)) (add_le_add (h _) (h _))

theorem scatter_upper :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ b : Geometry, N ≤ b.n →
      ∀ β : ℝ, 1 ≤ β → β ≤ (b.n:ℝ)^2 → ∀ x : Site b.n,
      (β+1) * (∫ U, scatter U x 0 1 * weight false β U ∂linkMeasure b.n) ≤
        C * mass false b.n β := by
  obtain ⟨C,c,N,t⟩ := site_mean
  refine ⟨32*C,by positivity,N,?_⟩
  intro b i β g k x
  have e (y : Site b.n) := ((site_cont y).mul (weight_continuous b false β)).integrable_of_hasCompactSupport
    (μ:=linkMeasure b.n) (HasCompactSupport.of_compactSpace _)
  have a := ((scatter_cont x).mul (weight_continuous b false β)).integrable_of_hasCompactSupport
    (μ:=linkMeasure b.n) (HasCompactSupport.of_compactSpace _)
  have h (U : Config b.n) := mul_le_mul_of_nonneg_right (scatter_cost U x)
    (weight_nonneg false β U)
  simp only [mul_assoc,add_mul] at h
  refine (mul_le_mul_of_nonneg_left (integral_mono a ?_ h) (by positivity : 0 ≤ β+1)).trans ?_
  · exact (((e _).add (e _)).add ((e _).add (e _))).const_mul 8
  · rw [integral_const_mul,integral_add,
      integral_add (e _) (e _),integral_add (e _) (e _)]
    linarith only [t b i β g k x,t b i β g k (retreat x 1),t b i β g k (retreat x 0),
      t b i β g k (retreat (retreat x 0) 1)]
    all_goals exact (e _).add (e _)

end ExactContacts.Fluctuation
