import XuGap.TimeColumnLimit
import XuGap.PolynomialColumn
import XuGap.PhysicalEvenShell

/-!
# A sufficient approximation at a fixed scale

Only compressions at integer energies have to converge. The polynomial
bounds on the approximants need not be uniform as the scale varies.
Both unbounded actions are read on the same dense smooth space.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)


structure FieldApprox (e : GapScale) (r : ℝ) (p : Bool) (D : ℝ → H →L[ℂ] H) where
  A : ℕ → CoreField S.resolution.smooth
  radius : ∀ n, LocalCorePair X.fields (columnBall e r 0) p (A n)
  k : ℕ
  K : ℝ
  growth : ∀ n, SliceGrowth ((A n).corner e) k K
  limit : ∀ j : ℕ, Tendsto (fun n => (A n).corner e (1+(j:ℝ))) atTop
    (𝓝 (D (1+(j:ℝ))))

variable {X} {e : GapScale} {D : ℝ → H →L[ℂ] H} {r R C : ℝ} {p : Bool} {m : ℕ}

theorem FieldApprox.localized (d : FieldApprox X e r p D)
    (h : SliceGrowth D m C) (b : ContDiffBump (0:ℝ)) (hr : r+b.rOut ≤ R) :
    SliceLocalized S e X.ground h X.fields R p (timeBump b) := by
  intro y v
  have ha := S.timeColumn_limit e X.ground h d.growth d.limit (timeBump b) y
  have hd (j : ℕ) :
      Tendsto (fun n => adjointSlice ((d.A n).corner e) (1+(j:ℝ))) atTop
        (𝓝 (adjointSlice D (1+(j:ℝ)))) :=
    (ContinuousLinearMap.adjoint.continuous.tendsto _).comp (d.limit j)
  have hb := S.timeColumn_limit e X.ground h.star (fun n => (d.growth n).star)
    hd (timeBump b) y
  exact LocalVector.limit (fun n =>
    X.polynomial_column (d.A n) e X.ground (d.growth n) b hr (d.radius n) y v)
    (((continuous_id (X := H →L[ℂ] H)).clm_apply (continuous_const (y := v))).continuousAt.tendsto.comp ha)
    (((continuous_id (X := H →L[ℂ] H)).clm_apply (continuous_const (y := v))).continuousAt.tendsto.comp hb)

theorem FieldApprox.terminal (d : FieldApprox X e r true D)
    (h : SliceGrowth D m C) (hr : r+columnBump.rOut ≤ R) (j : ℝ) :
    Nonempty (OddBoost 1 j (columnOdd C m R) (sliceTranslate S e D 1)) :=
  S.terminal_odd X.ground h (d.localized h columnBump hr) j

def FieldApprox.reading {B : ℝ → H →L[ℂ] H} {j : ℝ}
    (d : FieldApprox X e r true D) (h : SliceGrowth D m C)
    (hr : r+columnBump.rOut ≤ R)
    {P Y : S.resolution.smooth → S.resolution.smooth → ℂ}
    (hb : SliceEntry S e B P) (hd : SliceEntry S e D Y)
    (ht : ∀ E : ℝ, 0 < E → E ≤ 1 → ∃ V : AdaptedBoost X.action E, BoostEntry V j P Y) :
    OddReading X e j C R m B :=
  ⟨P,hb,Y,D,hd,h,d.localized h columnBump hr,ht⟩

#print axioms XuGap.FieldApprox.localized
#print axioms XuGap.FieldApprox.terminal

end XuGap
