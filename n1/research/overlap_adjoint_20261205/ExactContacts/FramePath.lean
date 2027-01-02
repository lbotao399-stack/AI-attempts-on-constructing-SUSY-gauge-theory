import ExactContacts.ShiftFactor

/-!
# Holomorphic Wilson path for an arbitrary reference frame
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualU1AdjointAlgebraU01
variable {u v : SU2} {t : ℝ}
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1BlockShiftU01 XuGap.MagneticGrid
variable {n : ℕ} {U V : Config n} {z : ℂ} {δ r : ℝ}
open XuGap.ActualU1WilsonGapAlgebraU01 (WilsonFrame)
variable (W : WilsonFrame (Slot n))

def addend (μ : Fin 4) (F R : Op n) :=
  (1 - (1/2:ℂ) • (F+R)) + W.gamma μ * ((1/2:ℂ) • (F-R))

def hamiltonian (U : Config n) (z : ℂ) :=
  W.chir * (-1 + ∑ μ, addend W μ (rotate false U μ z * W.T μ)
    (star (W.T μ) * rotate true U μ z))

theorem center_h (U : Config n) : hamiltonian W U 0 = W.H := by
  simp only [hamiltonian,rotate_zero,one_mul,mul_one]
  rfl

theorem path_analytic (h : ∀ l, denom (U l) z ≠ 0) :
    DifferentiableAt ℂ (hamiltonian W U) z := by
  unfold hamiltonian
  refine (differentiableAt_const _).mul ((differentiableAt_const _).add
    (DifferentiableAt.sum fun μ _ => ?_))
  have f := (rotate_analytic false μ h).mul (differentiableAt_const (W.T μ))
  have b := (differentiableAt_const (star (W.T μ))).mul (rotate_analytic true μ h)
  exact ((differentiableAt_const _).sub ((differentiableAt_const _).smul (f.add b))).add
    ((differentiableAt_const _).mul ((differentiableAt_const _).smul (f.sub b)))

theorem path_continuous (h : ∀ l, denom (U l) z ≠ 0) :
    ContinuousAt (fun A => hamiltonian W A z) U := by
  unfold hamiltonian
  refine continuousAt_const.mul (continuousAt_const.add
    (tendsto_finset_sum _ fun μ _ => ?_))
  have f := (rotate_continuous false μ h).mul (continuousAt_const (y:=W.T μ))
  have b := (continuousAt_const (y:=star (W.T μ))).mul (rotate_continuous true μ h)
  exact (continuousAt_const.sub (continuousAt_const.smul (f.add b))).add
    (continuousAt_const.mul (continuousAt_const.smul (f.sub b)))

variable [NeZero n] (V : Config n)
open LatticeGap

theorem ordinary_h (a : ∀ l, 0 < scale (U l) t) :
    hamiltonian (actualWilsonFrame V) U t = wilsonH (transport V t U) := by
  simp only [hamiltonian,addend,wilsonH,wilsonX,wilsonLap,wilsonDiff,
    ordinary_factor V _ a,star_mul,rotate_star a]
  rfl

theorem magnetic_h (a : ∀ l, 0 < scale (U l) t) :
    hamiltonian (LatticeDag.Periodic.frame V) U t = Magnetic.wilsonH (transport V t U) := by
  simp only [hamiltonian,addend,Magnetic.wilsonH,Magnetic.wilsonLap,Magnetic.wilsonDiff,
    magnetic_factor V _ a,star_mul,rotate_star a]
  rfl

end ExactContacts.Radial
