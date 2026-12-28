import XuGap.TranslationProfiles
import XuGap.StressContraction

/-!
# Construction of the full stress system from the physical normalization
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical ContDiff ENat
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F)
variable {f : HookFn} {v : V} {d : ℝ}
variable (U : SpinStress V) {κ : ℝ} {l : ℂ}
variable {C} [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    {R : PointLorentz C B} {P : PointParity R}
variable {U} {a : ι} {g : SpaceTest} {r t : ℝ}
variable (P) (w : StressNormalization C U)
    (hg : HasCompactSupport (⇑g : Momentum → ℂ)) (hk : tsupport g ⊆ localCone r)
    (hr : r < t) (ht : 1 ≤ t)

variable (i : TripleIndex → ι)
    (matchTest : ∀ p, C.represents (i p) (cartesian (F.tensor U κ l) p.1 p.2.1 p.2.2))

def StressNormalization.realize (hl : l = Complex.I ∨ l = -Complex.I) :
    StressSystem Z.fields i where
  T := C.stressTwo U
  J := C.currentThree
  c := realStarCoeff κ
  conserve j _ hf := C.test_conservation U w.div j hf
  localT := P.stress_local U w.even
  localJ := P.three_local
  exchange := C.current_exchange
  last := C.current_last
  identity t h hc := C.stress_identity U i matchTest t hc hl h
  ordinary := w.ordinary P

include P w matchTest in
theorem StressNormalization.inputs (hl : l = Complex.I ∨ l = -Complex.I) :
    Z.fields.stressInputs i :=
  (w.realize P i matchTest hl).inputs

#print axioms XuGap.StressNormalization.inputs

end XuGap
