import AngularSampling
import ArcSpin
import PhysicalMotion
import XuGap.PhysicalQuartic

/-!
# Arc identities read against the two parities on an arbitrary external band

The exceptional two-form is the rotated quartic field of the same
spin multiplet that supplies the small-energy estimates.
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
    {φ : V} {C : MultipletChart Z₀ F}
    {Y : Type} [AddCommGroup Y] [Module ℂ Y] {l : Y →ₗ[ℂ] V}
    {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
    {D : SphereModes A} {z : Z} {R : SpinSlots 1 5 →ₗ[ℂ] V}

theorem unit_column (hz : det z (perp z) = 1) : spinRay (components (bar z)) 0 = 1 := by
  apply Complex.ofReal_injective
  rw [spinRay_time,Complex.ofReal_add,← Complex.mul_conj,← Complex.mul_conj,Complex.ofReal_one]
  simp [det,perp] at hz
  simpa [components,bar,mul_comm,sub_eq_add_neg] using hz

omit [CompleteSpace H] in
theorem ray_identification (J : JointSpectrum H) (z : Z) (d : ℝ) :
    J.rayMoment d (components (bar z)) =
      ∑ i, (direction z i : ℂ) • J.axisMoment i d := by
  rw [← ray_component,Fin.sum_univ_two,JointSpectrum.rayMoment,columns_bar]
  rfl

def arc_U_read (C : MultipletChart Z₀ F) (φ : V) (z : Z)
    (a : SphereArc) (j : BandTest H) (t : ℝ) :=
  j.probe true (separated_mixed C (F.rayCurrent (components (bar z))) φ (a.point t 1) j.d -
    separated_mixed C (F.rayCurrent (components (bar z))) φ (a.point t 0) j.d)

def arc_N_read (C : MultipletChart Z₀ F) (φ : V)
    (a : SphereArc) (j : BandTest H) (t : ℝ) :=
  (j.probe true).toLinearMap.comp (arc_first C φ j.d a t)

def arc_M_read (C : MultipletChart Z₀ F) (R : SpinSlots 1 5 →ₗ[ℂ] V)
    (φ : V) (z : Z) (a : SphereArc) (j : BandTest H) (t : ℝ) :=
  j.probe false (∫ s in (0:ℝ)..1, arc_M C φ (components (bar z)) (components (perp z))
    (R (dottedQuartic (components (bar z)))) j.d a t s)

variable [MeasurableSpace L] {B : SpinKinematics Z₀.action} (T : SpinMultiplet C B R)
    {s : Sector J.resolution.smooth} {m : Motion s} {g : Generators m}
    {Λ : Type*} {P : PointFamily m Λ} (q : Charges g P.grade)

include T in
theorem arc_test (same : q.physical = Z₀.fields.susy)
    (h : PointScalar F φ) (hz : det z (perp z) = 1)
    (a : SphereArc) (j : BandTest H) (t : ℝ) :
    arc_U_read C φ z a j t =
      arc_N_read C φ a (j.along J z) t z +
        arc_M_read C R φ z a (j.charge Z₀ (components (perp z))) t := by
  have curl := T.curl (unit_column hz)
  rw [columns_bar,columns_perp,← columns_bar] at curl
  have delta : (conj (components (bar z))) 0 * components (perp z) 1 -
      (conj (components (bar z))) 1 * components (perp z) 0 = 1 := by
    rw [columns_bar]
    simpa [components,det] using hz
  have h₀ := arc_displacement (P := P) C a t q same h delta curl j.nonneg
  rw [arc_U_read,h₀,ray_identification,map_add]
  rfl

def read_U (C : MultipletChart Z₀ F) (φ : V) (D : SphereModes A)
    (z : Z) (x : A) (j : BandTest H) (t : ℝ) :=
  D.sample (fun a => arc_U_read C φ z a j t) x

def read_N (C : MultipletChart Z₀ F) (φ : V) (D : SphereModes A)
    (x : A) (j : BandTest H) (t : ℝ) : Z →ₗ[ℂ] ℂ :=
  D.sample (fun a => arc_N_read C φ a j t) x

def read_M (C : MultipletChart Z₀ F) (R : SpinSlots 1 5 →ₗ[ℂ] V)
    (φ : V) (D : SphereModes A) (z : Z) (x : A) (j : BandTest H) (t : ℝ) :=
  D.sample (fun a => arc_M_read C R φ z a j t) x

include T in
theorem sampled_displacement (same : q.physical = Z₀.fields.susy)
    (h : PointScalar F φ) (hz : det z (perp z) = 1)
    (D : SphereModes A) (x : A) (j : BandTest H) (t : ℝ) :
    read_U C φ D z x j t = read_N C φ D x (j.along J z) t z +
      read_M C R φ D z x (j.charge Z₀ (components (perp z))) t := by
  simp only [read_U,read_N,read_M,SphereModes.sample_apply,
    arc_test (P := P) T q same h hz,smul_add,Finset.sum_add_distrib,
    LinearMap.sum_apply,LinearMap.smul_apply]

#print axioms XuGap.EnergyUnits.unit_column
#print axioms XuGap.EnergyUnits.ray_identification
#print axioms XuGap.EnergyUnits.arc_test
#print axioms XuGap.EnergyUnits.sampled_displacement
end EnergyUnits
end XuGap
