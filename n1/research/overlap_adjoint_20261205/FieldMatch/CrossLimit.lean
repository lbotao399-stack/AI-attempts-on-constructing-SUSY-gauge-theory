import CrossEstimate
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Ordered unequal fields in operator norm

Uniformity holds for every continuous compact family of displacements
with time separated from zero. No estimate on the equal-time boundary
is used.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
open Continuum (PointFamily Motion Generators Sector Charges)

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z₀ : ContinuumSector J L ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {φ : V} (C : MultipletChart Z₀ F) {d e : ℝ}

def ordered_cross (C : MultipletChart Z₀ F) (v w : V) (x : FourMomentum) (d e : ℝ) :=
  J.read (external_wave x d) * cross_middle C v w x d e * J.read (external_wave x d)

def separated_cross (C : MultipletChart Z₀ F) (v w : V) (x : FourMomentum) (d : ℝ) :=
  limUnder atTop (ordered_cross C v w x d)

theorem cross_expansion (v w : V) (x : FourMomentum) (d e : ℝ) :
    ordered_cross C v w x d e = end_left J x d *
      (C.full v e * J.read (euclidean_wave x) * C.full w e) * end_right J x d := by
  simp only [ordered_cross,cross_middle,end_left,end_right,mul_assoc]

theorem cross_limit (v w : V) (x : FourMomentum) (hx : x.1 ≠ 0) (d : ℝ) :
    Tendsto (ordered_cross C v w x d) atTop (𝓝 (separated_cross C v w x d)) := by
  obtain ⟨g,hg,h⟩ := cross_summable C v w d (abs_pos.mpr hx)
  obtain ⟨B,hb⟩ := unit_limit (cross_middle C v w x d) hg (h.mono fun _ hn e he hu =>
    hn e he hu x le_rfl)
  have ha : Tendsto (ordered_cross C v w x d) atTop
      (𝓝 (J.read (external_wave x d) * B * J.read (external_wave x d))) :=
    (tendsto_const_nhds.mul hb).mul tendsto_const_nhds
  rwa [separated_cross,ha.limUnder_eq]

theorem cross_continuous (v w : V) (d e : ℝ) :
    Continuous fun x => cross_middle C v w x d e := by
  have hw : J.cut e * C.full w e = C.full w e := by
    have hh := congrArg (J.cut e * ·) (nested_field C w (le_refl e))
    dsimp only at hh
    rw [← mul_assoc,← mul_assoc,J.nested le_rfl,nested_field C w le_rfl] at hh
    exact hh.symm
  have a := (((continuous_const (y := J.cut d * C.full v e)).mul (continuous_mid J e)).mul
    (continuous_const (y := C.full w e))).mul (continuous_const (y := J.cut d))
  apply a.congr
  intro x
  change _ * (J.read (euclidean_wave x) * J.cut e) * C.full w e * J.cut d = _
  simp only [cross_middle,mul_assoc,← mul_assoc (J.cut e) (C.full w e),hw]

theorem cross_ends (v w : V) (x : FourMomentum) (d e : ℝ) :
    ordered_cross C v w x d e = end_left J x d * cross_middle C v w x d e * end_left J x d := by
  have h : J.cut d * cross_middle C v w x d e = cross_middle C v w x d e := by
    simp only [← mul_assoc,J.nested le_rfl,cross_middle]
  have k : cross_middle C v w x d e * J.cut d = cross_middle C v w x d e := by
    rw [cross_middle,mul_assoc,J.nested le_rfl]
  rw [ordered_cross,end_left,mul_assoc _ (J.cut d) (cross_middle _ _ _ _ _ _),h,
    (J.cut_comm (external_bounded x d) d).eq,← mul_assoc,
    mul_assoc _ (cross_middle _ _ _ _ _ _) (J.cut d),k]

#print axioms XuGap.EnergyUnits.cross_expansion
#print axioms XuGap.EnergyUnits.cross_limit
#print axioms XuGap.EnergyUnits.cross_continuous
#print axioms XuGap.EnergyUnits.cross_ends
end EnergyUnits
end XuGap
