import XuGap.SingleParity

/-!
# Actual multiplet fields moving on the spatial line

The reference units are arbitrary. At fixed scale the two physical
velocities are divided by the energy unit. No lower or upper bound
on the separation is required at a given noncoincident parameter.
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

variable {u v : V} {p q : Bool}

def physicalUnit : GapScale := ⟨1,by norm_num,le_rfl⟩

def MultipletChart.linePair (x y : Spatial) (u v : V) (t c : ℝ) :=
  J.atPair e (t • x) (t • y) (C.scaledPoint e u) (C.scaledPoint e v) c

def PointMultiplet.speed (F : PointMultiplet Z.fields.susy V τ)
    (e : GapScale) (x : Spatial) (u : V) :=
  F.vector ((e:ℝ)⁻¹ • spaceVector x) u

theorem MultipletChart.velocity (x : Spatial) (u : V) (t : ℝ) :
    CornerSlope (fun a => J.atSite e (a • x) (C.scaledPoint e u))
      (J.atSite e (t • x) (C.scaledPoint e (F.speed e x u))) t := by
  intro j
  have h := C.point_axis (mul_nonneg (by positivity : 0 ≤ 1+(j:ℝ)) e.property.1.le)
    ((e:ℝ)⁻¹ • spaceVector x) u t
  simp only [JointSpectrum.atSite,scaledPoint,PointMultiplet.speed,map_smul]
  simp_rw [smul_comm (e:ℝ)⁻¹]
  exact h

theorem MultipletChart.line_motion (hu : SingleParity F p u) (hv : SingleParity F q v)
    {t : ℝ} (h : t • x ≠ t • y) (c : ℝ) :
    HasDerivAt (fun a => C.linePair e x y u v a c)
      (C.pair e h (F.speed e x u) v c + C.pair e h u (F.speed e y v) c) t := by
  let r := ‖t • y - t • x‖/16
  have ht := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h))
  have hr : 0 < r := by unfold r; positivity
  let b : ContDiffBump (0:ℝ) := ⟨r/2,r,by positivity,by linarith⟩
  let s := {a : ℝ | 6*(r+b.rOut) < ‖a • y - a • x‖}
  have hs : IsOpen s := isOpen_lt continuous_const (by fun_prop)
  have ha : t ∈ s := by change 6*(r+r) < _; unfold r; linarith
  exact (C.approx hu e hr).motion (C.approx hv e hr)
    (C.approx (hu.vector ((e:ℝ)⁻¹ • spaceVector x)) e hr)
    (C.approx (hv.vector ((e:ℝ)⁻¹ • spaceVector y)) e hr)
    hs (fun a => a • x) (fun a => a • y) (b := b) (fun _ ha => ha)
    (fun a _ => C.velocity e x u a) (fun a _ => C.velocity e y v a) ha c

#print axioms XuGap.MultipletChart.velocity
#print axioms XuGap.MultipletChart.line_motion

end XuGap
