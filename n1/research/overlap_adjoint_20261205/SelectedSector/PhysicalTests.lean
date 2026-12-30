import SelectedSector.Restricted

/-! The angular tests refer only to a fixed linear space of arrays.
One restriction involves the unshifted scalar at the actual two
ordered slots of the physical tensor window. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}
variable {W L : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
variable {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J : Current Q bar s}
    {Z : ContinuumSector S L (Bool × W)}
variable [MeasurableSpace L] {B : SpinKinematics Z.action} {M : Motion Z}
variable {N : Laws J Z.fields} {O : Orbit J M B}
variable {E V Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup Y] [Module ℂ Y]
    {b : Y →ₗ[ℂ] E} {q : E →ₗ[ℂ] V} {neutral : Submodule ℂ E}
variable {I : Labels b q bar}
variable {T : Type} {p : Separated T (N.Space Z)} {L₀ : SiteData T (N.Space Z)}
    {tb : TensorBasis (N.Space Z)} {d m k : ℕ}
    {W₀ : TensorWindow tb m} {out : Fin k → N.Space Z}
attribute [local instance] sphere_compact angularHilbert_finite

def selectedSpace (N : Laws J Z.fields) (O : Orbit J M B) (I : Labels b q bar)
    (neutral : Submodule ℂ E) (d : ℕ) {tb : TensorBasis (N.Space Z)} (W₀ : TensorWindow tb m)
    (p : Separated T (N.Space Z)) (out : Fin k → N.Space Z) :
    Submodule ℂ (NativeCanonicalCoordinates d m k) :=
  compactSpace d W₀ (O.lorentz N) p out ⊓
    (LinearMap.range (window N I neutral)).comap
      (nativeCanonicalTensorRead out W₀.read (1,0) (N.phi Z) (N.phi Z))

structure PhysicalTests (N : Laws J Z.fields) (O : Orbit J M B) (I : Labels b q bar)
    (neutral : Submodule ℂ E) (d : ℕ) {tb : TensorBasis (N.Space Z)} (W₀ : TensorWindow tb m)
    (p : Separated T (N.Space Z)) (out : Fin k → N.Space Z)
    (L₀ : SiteData T (N.Space Z)) : Prop where
  contains : CollisionSpace (O.special N) (N.phi Z) (LinearMap.range W₀.restore)
  relations : AngularTests p L₀ W₀ out (selectedSpace N O I neutral d W₀ p out)

variable (h : PhysicalTests N O I neutral d W₀ p out L₀)

include h in
omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ V] in
theorem PhysicalTests.angular :
    AngularTests p L₀ W₀ out (compactSpace d W₀ (O.lorentz N) p out) :=
  h.relations.mono fun _ hz => hz.1

include h in
omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ V] in
theorem PhysicalTests.exclusion : Exclusion N I neutral p L₀ uniformAngle := by
  intro j hj
  refine h.relations.zero (O.special N) (N.phi Z) h.contains j ?_
  intro z
  have e : nativeCanonicalTensorRead out W₀.read (1,0) (N.phi Z) (N.phi Z) z.val ∈
      LinearMap.range (window N I neutral) := z.property.2
  obtain ⟨w,hw⟩ := e
  exact (congrArg (p.eval j) hw.symm).trans (hj w)

#print axioms XuGap.SelectedSector.selectedSpace
#print axioms XuGap.SelectedSector.PhysicalTests
#print axioms XuGap.SelectedSector.PhysicalTests.angular
#print axioms XuGap.SelectedSector.PhysicalTests.exclusion
end XuGap.SelectedSector
