import XuGap.SliceReading
import XuGap.SliceFubini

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

include w in
theorem ContinuumSector.sample_entry (j : ℕ) (t : ℝ) (x v : H) :
    ⟪x,(S.rescaledPieces e).piece j
      ((X.fields.smear a (scaledTest e b u.f u.support t)).act (S.lowInput e v))⟫_ℂ =
    ⟪x,sliceMean (spatialAverage S (originOp (X.fields.form a)) b e) u.f j 0 t v⟫_ℂ := by
  let f := scaledTest e b u.f u.support t
  have hf := scaledTest_compact e b u.f u.support t
  change ⟪x,(S.rescale e).resolution.band j
    ((X.fields.smear a f).act (S.lowInput e v))⟫_ℂ = _
  rw [← (S.rescale e).band_self]
  change ⟪(S.sliceInput e j x : H),((X.fields.smear a f).act (S.lowInput e v) : H)⟫_ℂ = _
  rw [X.fields.sample a f hf,dilated_integral
    (X.sample_integrable a f hf (S.sliceInput e j x) (S.lowInput e v)) e.property.1,
    sliceMean_inner S w]
  apply integral_congr_ae
  filter_upwards with s
  apply integral_congr_ae
  filter_upwards with y
  exact X.profile_value a e b u j t s y x v

include w in
theorem ContinuumSector.smear_identities :
    SmearIdentities X.fields a (originOp (X.fields.form a)) := by
  intro r _ b u e
  have h := spatialOrbit S e b w
  exact ⟨{
    pieces := S.rescaledPieces e
    resolve := fun v => (S.rescale e).resolution.exhaustive v
    degree := 5+m
    constant := fifthConstant C m
    point := h.field
    averaged := (h.mean u).field
    spatial := fun _ _ _ => rfl
    mean := h.average u
    spectrum := (h.mean u).spectrum
    component := fun j t v => ext_inner_left ℂ (fun x => X.sample_entry w e b u j t x v)
  }⟩

#print axioms XuGap.ContinuumSector.sample_integrable
#print axioms XuGap.ContinuumSector.sample_entry
#print axioms XuGap.ContinuumSector.smear_identities

end XuGap
