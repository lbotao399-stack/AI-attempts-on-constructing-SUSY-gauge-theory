import XuGap.SitePairing
import XuGap.ChartTranslation

/-!
# The bilinear map of the physical multiplet at any distinct sites

Each homogeneous summand is reached by compact smearing. We choose
the short time window after fixing the two spatial positions.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}

def MultipletChart.scaledPoint (v : V) (c : ℝ) := C.full v (c*e)

def MultipletChart.site (x : Spatial) : V →ₗ[ℂ] ℝ → H →L[ℂ] H :=
  (J.atLocation e x).comp (LinearMap.pi fun c => (LinearMap.proj (c*(e:ℝ))).comp C.full)

theorem MultipletChart.site_eq (x : Spatial) (v : V) :
    C.site e x v = J.atSite e x (C.scaledPoint e v) := rfl

theorem MultipletChart.site_parts (x : Spatial) (v : V) :
    C.site e x v = J.atSite e x (Z.pointSlice (C.label false v) e) +
      J.atSite e x (Z.pointSlice (C.label true v) e) := by
  funext c
  rw [C.site_eq,JointSpectrum.atSite,MultipletChart.scaledPoint,C.split,map_add]
  rfl

theorem MultipletChart.pair_sum (h : x ≠ y) (u v : V) :
    PairSummable J e (C.site e x u) (C.site e y v) := by
  let r := ‖y-x‖/16
  have ht := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h))
  have hr : 0 < r := by unfold r; positivity
  let b : ContDiffBump (0:ℝ) := ⟨r/2,r,by positivity,by linarith⟩
  have hs : 6*(r+b.rOut) < ‖y-x‖ := by change 6*(r+r) < _; unfold r; linarith
  have hp (p q : Bool) := (Z.pointApprox (C.label p u) e hr).summable
    (Z.pointApprox (C.label q v) e hr) hs
  rw [C.site_parts,C.site_parts]
  exact (((hp false false).add_right (hp false true)).1.add_left
    ((hp true false).add_right (hp true true)).1).1

def MultipletChart.pair (h : x ≠ y) : V →ₗ[ℂ] V →ₗ[ℂ] ℝ → H →L[ℂ] H :=
  pairLift (C.site e x) (C.site e y) (C.pair_sum e h)

theorem MultipletChart.pair_eq (h : x ≠ y) (u v : V) :
    C.pair e h u v = J.atPair e x y (C.scaledPoint e u) (C.scaledPoint e v) := rfl

#print axioms XuGap.MultipletChart.site_eq
#print axioms XuGap.MultipletChart.site_parts
#print axioms XuGap.MultipletChart.pair_sum
#print axioms XuGap.MultipletChart.pair_eq

end XuGap
