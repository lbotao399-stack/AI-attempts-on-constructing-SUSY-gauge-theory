import SelectedSector.PlaquetteLaw

/-! Separate the extensive Wilson constant analytically. At
every complex displacement, only the bounded real deficit is
tilted and the same original collar and signed Pfaffian are used. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open LatticeGap LatticeDag.Energy ActualFiniteSU2OverlapU01 Recon.Partition
open ActualU1GaugeAdmissionU01 ActualU1GaugeContinuityU01

variable {n : ℕ} {β : ℝ} (p : PlaquetteLaw n)

def PlaquetteLaw.tilt (t : ℂ) : ℂ :=
  ∫ U, Complex.exp (t * p.X U) * (p.w U:ℂ) ∂linkMeasure n

def PlaquetteLaw.realTilt (t : ℝ) : ℝ :=
  ∫ U, Real.exp (t * p.X U) * p.w U ∂linkMeasure n

theorem PlaquetteLaw.tilt_real (t : ℝ) : p.tilt (t:ℂ) = (p.realTilt t : ℂ) := by
  unfold tilt realTilt
  rw [←integral_complex_ofReal]
  simp only [Complex.ofReal_mul,Complex.ofReal_exp]

theorem PlaquetteLaw.tilt_zero : p.realTilt 0 = p.moment 0 := by
  simp only [realTilt,moment,pow_zero,zero_mul,Real.exp_zero]

theorem PlaquetteLaw.nonnegative_tilt (t : ℝ) : 0 ≤ p.realTilt t :=
  integral_nonneg fun U => mul_nonneg (Real.exp_pos _).le (p.positive U)

theorem plaquette_move (q : Site n → Fin 4 → Fin 4 → Mat2) (t : ℂ) :
    (∏ x, ∏ μ, ∏ ν, if μ < ν then weightC ((β:ℂ)-t) (q x μ ν) else 1) =
      Complex.exp (-t * (6*(n:ℂ)^4)) * Complex.exp (t * plaquetteDeficit q) *
        (wilsonProduct β q : ℂ) := by
  have initial : (wilsonProduct β q:ℂ) =
      (∏ x, ∏ μ, ∏ ν, if μ < ν then weightC β (q x μ ν) else 1) := by
    unfold wilsonProduct
    push_cast
    refine Finset.prod_congr rfl fun x _ => Finset.prod_congr rfl fun μ _ =>
      Finset.prod_congr rfl fun ν _ => ?_
    split_ifs
    · exact (weight_real _ _).symm
    · rfl
  rw [initial,prod_weight,prod_weight,←mul_assoc,←Complex.exp_add,←Complex.exp_add]
  congr 2
  unfold plaquetteDeficit
  push_cast
  ring

theorem ordinary_tilt (g : Geometry) (hb : 0 ≤ β) (t : ℂ) :
    zA g.n ((β:ℂ)-t) = Complex.exp (-t * (6*(g.n:ℂ)^4)) * (ordinaryLaw g β hb).tilt t := by
  rw [zA,PlaquetteLaw.tilt,←integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  change (∏ x, ∏ μ, ∏ ν, if μ < ν then weightC ((β:ℂ)-t) (plaquette U x μ ν) else 1) *
    vacuum U 0 = _
  dsimp only
  rw [plaquette_move,←ordinary_weight_real g β hb U,mul_assoc,mul_assoc]
  rfl

theorem periodic_tilt (g : Geometry) (β : ℝ) (t : ℂ) :
    zP g.n ((β:ℂ)-t) = Complex.exp (-t * (6*(g.n:ℂ)^4)) * (periodicLaw g β).tilt t := by
  rw [zP,PlaquetteLaw.tilt,←integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  change (∏ x, ∏ μ, ∏ ν, if μ < ν then weightC ((β:ℂ)-t) (magneticFaces U x μ ν) else 1) *
    Magnetic.berezin U 0 1 = _
  dsimp only
  rw [plaquette_move,←periodic_weight_real g β U,mul_assoc,mul_assoc]
  rfl

theorem ordinary_tilt_real (g : Geometry) (hb : 0 ≤ β) (t : ℝ) :
    (denominator (n:=g.n) (β-t) 0).re =
      Real.exp (-t * (6*(g.n:ℝ)^4)) * (ordinaryLaw g β hb).realTilt t := by
  have h := ordinary_tilt g hb t
  rw [←Complex.ofReal_sub,zA_real,PlaquetteLaw.tilt_real] at h
  rw [h]
  exact congrArg Complex.re
    (show Complex.exp (-(t:ℂ) * (6*(g.n:ℂ)^4)) * _ =
      ((Real.exp (-t * (6*(g.n:ℝ)^4)) * _ : ℝ) : ℂ) by push_cast; rfl)

theorem periodic_tilt_real (g : Geometry) (β t : ℝ) :
    (Magnetic.vacuum g.n (β-t) 0).re =
      Real.exp (-t * (6*(g.n:ℝ)^4)) * (periodicLaw g β).realTilt t := by
  have h := periodic_tilt g β t
  rw [←Complex.ofReal_sub,zP_real,PlaquetteLaw.tilt_real] at h
  rw [h]
  exact congrArg Complex.re
    (show Complex.exp (-(t:ℂ) * (6*(g.n:ℂ)^4)) * _ =
      ((Real.exp (-t * (6*(g.n:ℝ)^4)) * _ : ℝ) : ℂ) by push_cast; rfl)

#print axioms XuGap.SelectedSector.PlaquetteLaw.tilt
#print axioms XuGap.SelectedSector.PlaquetteLaw.realTilt
#print axioms XuGap.SelectedSector.PlaquetteLaw.tilt_real
#print axioms XuGap.SelectedSector.PlaquetteLaw.tilt_zero
#print axioms XuGap.SelectedSector.PlaquetteLaw.nonnegative_tilt
#print axioms XuGap.SelectedSector.plaquette_move
#print axioms XuGap.SelectedSector.ordinary_tilt
#print axioms XuGap.SelectedSector.periodic_tilt
#print axioms XuGap.SelectedSector.ordinary_tilt_real
#print axioms XuGap.SelectedSector.periodic_tilt_real
end XuGap.SelectedSector
