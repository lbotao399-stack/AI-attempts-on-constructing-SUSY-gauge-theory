import PhysicalBrackets

/-!
# A common translation action and the dotted variation on every local field
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
open Continuum (PointFamily Motion Generators Sector Charges)

set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5500

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z₀ : ContinuumSector J L ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {Y : Type} [AddCommGroup Y] [Module ℂ Y] {l : Y →ₗ[ℂ] V}
    {z : Z} {R : RotationFields Y} {e : ℝ}

def BandTest.along (J : JointSpectrum H) (z : Z) (j : BandTest H) : BandTest H :=
  ⟨j.d,j.nonneg,fun p => (j.probe p).comp
    (bandTranslate (∑ i, (direction z i : ℂ) • J.axisMoment i j.d))⟩

variable (a : FrameCharges F l R (components z) (components (perp z)))
    (C : MultipletChart Z₀ F)

include a in
theorem FrameCharges.part_along (he : 0 ≤ e) (v : Y) (p : Bool) :
    C.part p e (l (R.along (components (bar z)) v)) =
      bandTranslate (∑ i, (direction z i : ℂ) • J.axisMoment i e) (C.part p e (l v)) := by
  simp only [RotationFields.along,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,
    a.derivative,polar_derivative C he]
  rw [translation_sum _ (fun i => polar_moment J i (components z) e),ray_component]

include a in
theorem FrameCharges.move_along (j : BandTest H) (v : Y) :
    band_eval C l j (R.along (components (bar z)) v) = band_eval C l (j.along J z) v := by
  change j.probe false (C.part false j.d (l (R.along (components (bar z)) v))) +
    j.probe true (C.part true j.d (l (R.along (components (bar z)) v))) = _
  rw [a.part_along C j.nonneg,a.part_along C j.nonneg]
  rfl

variable {s : Sector J.resolution.smooth} {m : Motion s}
    {g : Generators m} {Λ : Type*} {P : PointFamily m Λ} (q : Charges g P.grade)

include a in
theorem FrameCharges.bare_along (same : q.physical = Z₀.fields.susy)
    (he : 0 < e) (v : Y) :
    C.full (l (R.along (components (bar z)) v)) e = bareP g he.le z (C.full (l v) e) := by
  rw [C.split,C.split (l v),a.part_along C he.le,a.part_along C he.le,← map_add,
    ← ray_component J,← translation_sum]
  exact bare_moment (P := P) q same he z _

include a in
theorem FrameCharges.bare_q (same : q.physical = Z₀.fields.susy)
    (he : 0 ≤ e) {v : Y} (hv : SingleParity F false (l v)) :
    C.full (l (R.q v)) e = bareQ q he z (C.full (l v) e) := by
  rw [a.dotted,C.polar_bar hv _ he,bare_dotted (P := P) q same he]

#print axioms XuGap.EnergyUnits.FrameCharges.part_along
#print axioms XuGap.EnergyUnits.FrameCharges.move_along
#print axioms XuGap.EnergyUnits.FrameCharges.bare_along
#print axioms XuGap.EnergyUnits.FrameCharges.bare_q
end EnergyUnits
end XuGap
