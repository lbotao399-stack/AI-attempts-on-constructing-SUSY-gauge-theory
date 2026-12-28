import ArcWords

/-!
# Deriving the angular word from its two primitives

The remainder of the difference of the separated first descendants
is obtained by moving the two bounded actions to the probes. There
is no separate Wilson remainder assumption on this difference.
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
variable [MeasurableSpace L] {B : SpinKinematics Z₀.action} (T : SpinMultiplet C B R)
    {s : Sector J.resolution.smooth} {m : Motion s} {g : Generators m}
    {Λ : Type*} {P : PointFamily m Λ} (q : Charges g P.grade)
variable (N : ArcWilson C l true (first_integral C φ))
    (M : ArcWilson C l false (second_integral C R φ z))
    (D : SphereModes A) (faith : band_separation C l)
    {R₀ : RotationFields Y} (a : FrameCharges F l R₀ (components z) (components (perp z)))

def variation_word (T : SpinMultiplet C B R) (q : Charges g P.grade)
    (N : ArcWilson C l true (first_integral C φ))
    (M : ArcWilson C l false (second_integral C R φ z))
    (D : SphereModes A) (faith : band_separation C l)
    (a : FrameCharges F l R₀ (components z) (components (perp z)))
    (same : q.physical = Z₀.fields.susy)
    (h : PointScalar F φ) (hz : det z (perp z) = 1) :
    AngularWord (band_tests C l faith) A where
  n := N.n + M.n
  c := Fin.append N.c M.c
  field x := Fin.append (fun i => R₀.along (components (bar z)) (N.coefficient D x z i))
    (fun k => R₀.q (M.coefficient D x () k))
  test x := read_U C φ D z x
  rem x j := by
    have n := (first_word N D faith).rem (x,z) (j.along J z)
    have r := (second_word M D faith).rem x (j.charge Z₀ (components (perp z)))
    have h₁ := n.add r
    rw [add_zero] at h₁
    apply h₁.congr'
    filter_upwards with t
    rw [sampled_displacement (P := P) T q same h hz D x j t,Fin.sum_univ_add]
    simp only [first_word,second_word,Fin.append_left,Fin.append_right,band_tests,
      a.move_along C,a.move_q C]
    abel

def arc_motion (T : SpinMultiplet C B R) (q : Charges g P.grade)
    (N : ArcWilson C l true (first_integral C φ))
    (M : ArcWilson C l false (second_integral C R φ z))
    (D : SphereModes A) (faith : band_separation C l)
    (a : FrameCharges F l R₀ (components z) (components (perp z)))
    (same : q.physical = Z₀.fields.susy)
    (h : PointScalar F φ) (hz : det z (perp z) = 1) :
    PhysicalMotion faith D.expansion (first_word N D faith) z where
  U := variation_word (P := P) T q N M D faith a same h hz
  M := second_word M D faith
  even := second_even M D faith
  motion x j := Eventually.of_forall fun t => sampled_displacement (P := P) T q same h hz D x j t

theorem angular_coefficients (same : q.physical = Z₀.fields.susy)
    (h : PointScalar F φ) (hz : det z (perp z) = 1)
    (x : A) (t : ℝ) :
    (arc_motion (P := P) T q N M D faith a same h hz).U.localSum x t =
      R₀.along (components (bar z)) ((first_word N D faith).localSum (x,z) t) +
        R₀.q ((second_word M D faith).localSum x t) := by
  simp only [AngularWord.localSum,arc_motion,variation_word,first_word,second_word,
    Fin.sum_univ_add,Fin.append_left,Fin.append_right,map_sum,map_smul]

theorem angular_identity (same : q.physical = Z₀.fields.susy)
    (h : PointScalar F φ) (hz : det z (perp z) = 1)
    (fp : FinitePart) (w : Momentum) :
    (arc_motion (P := P) T q N M D faith a same h hz).U.part fp (D.ev w) =
      R₀.along (components (bar z)) ((first_word N D faith).part fp (D.ev w,z)) +
        R₀.q ((second_word M D faith).part fp (D.ev w)) := by
  have k := ((arc_motion (P := P) T q N M D faith a same h hz).read a).displacement fp w
    (read_N C φ D) (fun _ _ _ => .rfl)
  simp only [AngularMotion.primitive,D.expansion_lift] at k
  exact k

#print axioms XuGap.EnergyUnits.angular_coefficients
#print axioms XuGap.EnergyUnits.angular_identity
end EnergyUnits
end XuGap
