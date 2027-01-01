import XuGap.ScaledSpatial
import XuGap.ShortSeed

/-!
# Change of the point constants in an interval resolution

A field in the scaled coordinates need only be individually polynomially
bounded. We re-estimate the orbit and its compact average from the point
compressions, without passing their original estimates to the limit.
-/

noncomputable section

open MeasureTheory Filter Topology Set

namespace XuGap

variable {H D : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [AddCommGroup D] [Module ℂ D] {R : EnergyPieces D H} {m n : ℕ} {C K : ℝ}

variable {A B : TimeField R m C} {r : ℝ} {u : ShortSeed r}

variable [CompleteSpace H]

variable {ι : Type*} {S : JointSpectrum H}
  {F : ContinuumFields S.resolution ι} {a : ι} {X : ℝ → H →L[ℂ] H}
  {b : ContDiffBump (0:Spatial)} {e : GapScale}

def JointSpectrum.lowInput (S : JointSpectrum H) (e : GapScale) (v : H) :
    S.resolution.smooth := ⟨S.cut e v,S.cut_smooth e v⟩

variable (w : FieldGrowth X 5 C m)

end XuGap
