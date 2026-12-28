import D4Bridge.JointSmear
import D4Bridge.TableConvergence
import XuGap.SliceApprox

/-! Take the two limits of the field approximation separately. Only the
inner sequence for one fixed outer index has to share a polynomial
bound. The resulting pair acts on an arbitrary number of input bands. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open Real
open scoped ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {S : JointSpectrum H}
    {X : ContinuumSector S Λ ι} {O : Set Momentum} {p q : Bool}
    {F : CoreField S.resolution.smooth} {A B : H →L[ℂ] H} {d r R : ℝ} {e : GapScale}

theorem input_outer {U : ℕ → ℝ → H →L[ℂ] H} {D : ℝ → H →L[ℂ] H}
    {m k : ℕ} {C K : ℝ} (h : SliceGrowth D m C)
    (a : ∀ i, SliceGrowth (U i) k K) (lim : MatrixLimit U D atTop)
    (e : GapScale) (f : TimeTest) (n : ℕ)
    (locality : ∀ i, inputPair X O p d (tableRight S e (a i) f n)
      (tableRight S e (a i).star f n)) :
    inputPair X O p d (tableRight S e h f n) (tableRight S e h.star f n) := by
  have hl : MatrixLimit (fun i => adjointSlice (U i)) (adjointSlice D) atTop :=
    fun j => (ContinuousLinearMap.adjoint.continuous.tendsto _).comp (lim j)
  exact inputPair_limit locality (tableRight_limit S e h a lim f n)
    (tableRight_limit S e h.star (fun i => (a i).star) hl f n)

theorem slice_joint {D : ℝ → H →L[ℂ] H} {m : ℕ} {C : ℝ} (h : SliceGrowth D m C)
    (a : SliceApprox X e r p D) (b : ContDiffBump (0:ℝ)) (n : ℕ) :
    inputPair X (columnBall e (r+b.rOut) 0) p ((1+(n:ℝ))*e)
      (tableRight S e h (timeBump b) (n+1))
      (tableRight S e h.star (timeBump b) (n+1)) := by
  obtain ⟨U,k,K,hu,g⟩ := a
  apply input_outer h (fun i => (g i).1) hu
  intro i
  obtain ⟨u⟩ := (g i).2
  apply input_outer (g i).1 u.growth u.limit
  exact fun j => smear_joint (u.radius j) (u.growth j) b n

#print axioms XuGap.NativeSchwartz.input_outer
#print axioms XuGap.NativeSchwartz.slice_joint
end XuGap.NativeSchwartz
