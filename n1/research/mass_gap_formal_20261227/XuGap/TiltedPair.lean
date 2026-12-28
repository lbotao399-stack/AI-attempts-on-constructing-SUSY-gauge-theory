import XuGap.TiltExchange

/-!
# A polynomial pair admissible for the boosted time direction

Only the action on core vectors is transformed. The locality input
is the original sector's exchange at spacelike separation.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)

variable {X} {e : GapScale} {D F : ℝ → H →L[ℂ] H} {r : ℝ} {p q : Bool}
    {U V : CoreField S.resolution.smooth} {x y : Spatial} {g : L}
    {φ : ContDiffBump (0:ℝ)} {m : ℕ} {C : ℝ}

theorem ContinuumSector.small_shift (X : ContinuumSector S L ι)
    (h : LocalCorePair X.fields (columnBall e r x) p U)
    {z : Momentum} (hz : ‖z‖ ≤ (e:ℝ)⁻¹*r) :
    LocalPolynomial X.fields (columnBall e (r+r) x) p ((S.shiftSymmetry z).V.conj U.act) :=
  ((X.carries_shift z _).polynomial h.1).enlarge (columnBall_drift hz)

def ContinuumSector.tiltedPair (X : ContinuumSector S L ι) (g : L)
    (a : LocalCorePair X.fields (columnBall e r x) p U)
    (b : LocalCorePair X.fields (columnBall e r y) q V)
    (hs : 6*(r+r) < ‖y-x‖)
    (ht : ∀ t : ℝ, |t| < φ.rOut → ‖X.action.tilt g e t‖ ≤ (e:ℝ)⁻¹*r)
    (hu : SliceGrowth (((X.action.symmetry g).map U).corner e) m C)
    (hv : SliceGrowth (((X.action.symmetry g).map V).corner e) m C) :
    PolynomialPair S e m C φ where
  left := (X.action.symmetry g).map U
  right := (X.action.symmetry g).map V
  p := p
  q := q
  first := hu
  second := hv
  gap t s he hf := by
    rw [X.action.tilt_shift,X.action.tilt_shift]
    exact (X.action.symmetry g).exchange ((X.small_shift a (ht t he)).spacelike
      (X.small_shift b (ht s hf)) (columnBall_apart e _ hs))

#print axioms XuGap.ContinuumSector.small_shift

end XuGap
