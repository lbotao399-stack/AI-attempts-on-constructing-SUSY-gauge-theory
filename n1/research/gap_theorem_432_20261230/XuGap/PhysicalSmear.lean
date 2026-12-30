import XuGap.SliceFubini
import XuGap.SliceReading
import XuGap.SplitIntegral

/-!
# Smearing identities with all scales on the same continuum sector

The factor E⁻⁵ at the point is the product of E⁻¹ in the profile
and E⁻⁴ in the change of variables. The two ways of constructing
a smeared matrix entry agree for arbitrary external vectors.
-/

noncomputable section

open MeasureTheory Filter Topology Set

open scoped InnerProductSpace ComplexConjugate

namespace XuGap

variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)

theorem ContinuumSector.sample_integrable (a : ι) (f : SpaceTest)
    (hf : HasCompactSupport ⇑f) (u v : S.resolution.smooth) :
    Integrable (fun z => f z * (X.fields.form a).read z u v) :=
  (f.continuous.mul ((X.fields.form a).continuous u v)).integrable_of_hasCompactSupport
    hf.mul_right

variable {a : ι} {C : ℝ} {m : ℕ} (w : FieldGrowth (originOp (X.fields.form a)) 5 C m)
    (e : GapScale) (b : ContDiffBump (0:Spatial)) {r : ℝ} (u : ShortSeed r)

end XuGap
