import XuGap.AxisCut
import XuGap.UnitSupport

/-!
# One expansion suffices for both frames

The unit-energy member of the adapted family gives the same
reference field as all its longitudinal boosts.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {u v : WeylPair} {i : ℝ} (T : SpinFrame Z u v)
    {D Y : ℝ → H →L[ℂ] H}

def SpinFrame.axesBoost : AdaptedBoost Z.action 1 := T.boost physicalUnit

theorem SpinFrame.recover_axes (h : T.unitTurn i D Y)
    (p : CoherentSlice J physicalUnit Y) {c : ℝ} (hc : 0 < c) :
    T.axesBoost.axesAt c (D c) = Y c := by
  let B := T.axesBoost
  have k (a : H) : FiniteLeg J physicalUnit c ((Z.action.motion B.g).W (B.axisLeg c a)) := by
    rw [B.axis_value]
    simpa only [physicalUnit,mul_one] using FiniteLeg.cut J physicalUnit c a
  apply ContinuousLinearMap.ext
  intro b
  apply ext_inner_left ℂ
  intro a
  have d := h physicalUnit hc hc (B.axis_finite c a) (B.axis_finite c b) (k a) (k b)
  have e : boostFactor physicalUnit i = 1 := by simp [physicalUnit,boostFactor]
  rw [e,one_mul,show (T.boost physicalUnit).g = B.g from rfl,
    B.axis_value,B.axis_value] at d
  rw [AdaptedBoost.axes_entry,← d,(J.cut_band _).hermitian,
    ← ContinuousLinearMap.mul_apply,← ContinuousLinearMap.mul_apply]
  have m := p hc le_rfl
  simp only [physicalUnit,mul_one,compressed] at m
  rw [m]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [CompleteSpace E]
    {cut : ℝ → E →L[ℂ] (H →L[ℂ] H)}
    (M : WilsonWord E) (fp : FinitePart)

def SpinFrame.axesCut (cut : ℝ → E →L[ℂ] (H →L[ℂ] H)) (c : ℝ) :=
  (T.axesBoost.axesAt c).comp (cut c)

theorem SpinFrame.transport_word {A : ℝ → ℝ → H →L[ℂ] H}
    (h : ∀ t, 0 ≤ t → T.unitTurn i (fun c => cut c (M.field t)) (A t))
    (p : ∀ t, 0 ≤ t → CoherentSlice J physicalUnit (A t)) :
    T.unitTurn i (fun c => cut c (M.integrated fp))
      (fun c => T.axesCut cut c (M.integrated fp)) := by
  intro e
  apply M.cut_turn M fp
  intro t ht
  exact SliceTurn.congr (h t ht e) (fun _ _ => rfl)
    (fun _ hc => (T.recover_axes (h t ht) (p t ht) hc).symm)

#print axioms XuGap.SpinFrame.recover_axes
#print axioms XuGap.SpinFrame.transport_word

end XuGap
