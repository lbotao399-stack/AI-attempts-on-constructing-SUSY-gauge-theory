import XuGap.CoreMultiplet

/-!
# The word multiplet uses the original operators on the original H

The physical labels and both charged components are unchanged.
The map into the Cartesian tensor uses the full Pauli reconstruction.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {U : SpinStress V} {M : V →ₛₗ[starRingEnd ℂ] V}
    (C : MultipletChart Z F) (P : FieldCore F U M)

def MultipletChart.wordChart : MultipletChart Z P.fields where
  test := C.test
  label p v := C.label p v
  sample f hf p v := C.sample f hf p v

theorem MultipletChart.word_full (x : P.K) :
    (C.wordChart P).full x = C.full x := rfl

theorem MultipletChart.word_primary :
    (C.wordChart P).primary = C.primary := by
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro b
  apply LinearMap.ext
  intro c
  rfl

theorem MultipletChart.word_secondary :
    (C.wordChart P).secondary = C.secondary := by
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro b
  apply LinearMap.ext
  intro c
  rfl

theorem MultipletChart.word_covariance [MeasurableSpace Λ]
    {B : SpinKinematics Z.action} (hb : C.axialCovariance B) :
    (C.wordChart P).axialCovariance B :=
  fun g v => hb g v

theorem MultipletChart.word_test {κ : ℝ} {l : ℂ} (i : TripleIndex → ι)
    (a : ∀ p, C.represents (i p) (cartesian (F.tensor U κ l) p.1 p.2.1 p.2.2))
    (p : TripleIndex) :
    (C.wordChart P).represents (i p)
      (cartesian (P.fields.tensor P.stressField κ l) p.1 p.2.1 p.2.2) := by
  change C.represents _ (P.K.subtype (cartesian
    (P.fields.tensor P.stressField κ l) p.1 p.2.1 p.2.2))
  rw [P.component]
  exact a p

#print axioms XuGap.MultipletChart.word_full
#print axioms XuGap.MultipletChart.word_primary
#print axioms XuGap.MultipletChart.word_secondary
#print axioms XuGap.MultipletChart.word_covariance
#print axioms XuGap.MultipletChart.word_test

end XuGap
