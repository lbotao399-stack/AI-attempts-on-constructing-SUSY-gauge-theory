import Su2Quartic.Trees
import Su2Weighted.Support

/-! Telescope only the finite Wilson and transport polynomials on hybrids. The sign and inverses will use the two original endpoints. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Quartic
open XuGap.Su2Construction.Schur
open XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

open XuGap.Su2Construction.Weighted XuGap.Su2Construction.Fine
open CliffordAlgebra
open XuGap.Su2Construction.Scalar
variable {n l : ℕ}


open XuGap.Su2Construction.Network
open XuGap.Su2Construction.Weighted
variable {β m M t : ℝ} {d : Window}

/-- Weighted size of the complete link difference. -/
def change (f g : Site n → ℝ) (Z W : Links n) : ℝ :=
  ∑ e, Real.exp (f e.1 - g e.1) * ‖Z e - W e‖

theorem change_nonneg (f g : Site n → ℝ) (Z W : Links n) : 0 ≤ change f g Z W :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem hybrid_bound {E : Type} [NormedAddCommGroup E] (F : Links n → E)
    (f g : Site n → ℝ) (C : ℝ)
    (h : ∀ {e : Link n} {Z W : Links n}, Weighted.Except e Z W →
      (∀ e, ‖Z e‖ ≤ 2) → (∀ e, ‖W e‖ ≤ 2) →
      ‖F Z - F W‖ ≤ C * (Real.exp (f e.1 - g e.1) * ‖Z e - W e‖))
    {Z W : Links n} (hz : ∀ e, ‖Z e‖ ≤ 2) (hw : ∀ e, ‖W e‖ ≤ 2) :
    ‖F Z - F W‖ ≤ C * change f g Z W := by
  classical
  let X (s : Finset (Link n)) : Links n := fun e => if e ∈ s then Z e else W e
  have small (s : Finset (Link n)) (e : Link n) : ‖X s e‖ ≤ 2 := by
    unfold X
    split
    · exact hz e
    exact hw e
  have H (s : Finset (Link n)) :
      ‖F (X s) - F W‖ ≤ C * ∑ e ∈ s, Real.exp (f e.1 - g e.1) * ‖Z e - W e‖ := by
    induction s using Finset.induction_on with
    | empty =>
      rw [show X ∅ = W by funext e; simp [X],sub_self,norm_zero,Finset.sum_empty,mul_zero]
    | @insert e s he ih =>
      have hh : Weighted.Except e (X (insert e s)) (X s) := by
        intro a ha
        simp [X,ha]
      have hstep := h hh (small _) (small _)
      rw [show X (insert e s) e = Z e by simp [X],show X s e = W e by simp [X,he]] at hstep
      rw [Finset.sum_insert he,mul_add]
      exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hstep ih)
  have he : X Finset.univ = Z := by funext e; simp [X]
  simpa only [he,change] using H Finset.univ

theorem single_norm {e : Link n} {Z W : Links n} (he : Weighted.Except e Z W) :
    ‖Z-W‖ ≤ ‖Z e-W e‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro a
  by_cases h : a = e
  · subst a; exact le_rfl
  simp [he a h]

end XuGap.Su2Construction.Quartic
end
