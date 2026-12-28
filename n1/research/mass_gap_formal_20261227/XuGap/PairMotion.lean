import XuGap.TrialMotion

/-!
# Differentiation through the separated-point limit

Assume only the single-field velocities on finite bands. The
two derivative terms converge uniformly on the same open set.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)


variable {X} {e : GapScale} {D F : ℝ → H →L[ℂ] H} {r : ℝ} {p q : Bool}
  {x y : Spatial} {b : ContDiffBump (0:ℝ)}
  (d : FieldApprox X e r p D) (f : FieldApprox X e r q F)

variable {D' F' : ℝ → H →L[ℂ] H} {p' q' : Bool}
  (d' : FieldApprox X e r p' D') (f' : FieldApprox X e r q' F')

include d f d' f' in
theorem FieldApprox.motion {s : Set ℝ} (hs : IsOpen s) (x y : ℝ → Spatial)
    (ha : ∀ t ∈ s, 6*(r+b.rOut) < ‖y t-x t‖)
    (hd : ∀ t ∈ s, CornerSlope (fun a => S.atSite e (x a) D) (S.atSite e (x t) D') t)
    (hf : ∀ t ∈ s, CornerSlope (fun a => S.atSite e (y a) F) (S.atSite e (y t) F') t)
    {t : ℝ} (ht : t ∈ s) (c : ℝ) :
    HasDerivAt (fun a => S.atPair e (x a) (y a) D F c)
      (S.atPair e (x t) (y t) D' F c + S.atPair e (x t) (y t) D F' c) t := by
  have hu := (d'.trials f s x y ha c).add (d.trials f' s x y ha c)
  exact hasDerivAt_of_tendstoUniformlyOn (f := fun k a =>
    siteTrial S e D F c k (x a) (y a)) hs hu
    (Eventually.of_forall fun k a h => (hd a h).trial S e (hf a h) c k)
    (fun a h => (d.trials f s x y ha c).tendsto_at h) ht

#print axioms XuGap.FieldApprox.motion

end XuGap
