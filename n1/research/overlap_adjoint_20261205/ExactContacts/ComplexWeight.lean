import ExactContacts.CouplingEstimate

/-!
# The full complex bare-coupling functions in the construction
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeGap LatticeGap.Xi ExactContacts.Marked ExactContacts.Radial
namespace ExactContacts.Curvature

variable {n : ℕ} [NeZero n] {β t c C : ℝ}

open LatticeDag.Energy

def complexGauge (P : Bool) (z : ℂ) (U : Config n) :=
  ∏ x, ∏ μ, ∏ ν, if μ < ν then weightC z (face P U x μ ν) else 1

def partition (P : Bool) (n : ℕ) [NeZero n] : ℂ → ℂ := if P then zP n else zA n

theorem complex_shift (P : Bool) (β : ℝ) (z : ℂ) (U : Config n) :
    complexGauge P (β+z) U =
      Complex.exp (z * ↑(Recon.Partition.action (face P U))) * (bare P β U : ℂ) := by
  have t : (bare P β U : ℂ) = complexGauge P β U := by
    cases P <;> simp [bare,complexGauge,face,gaugeDensity,Magnetic.gaugeDensity,
      weight_real,apply_ite (Complex.ofReal)]
  rw [t,complexGauge,complexGauge,Recon.Partition.prod_weight,Recon.Partition.prod_weight,
    add_mul,Complex.exp_add]
  ring

theorem shifted_integral (b : Geometry) (P : Bool) (β : ℝ) (z : ℂ) :
    partition P b.n (β+z) =
      ∫ U, Complex.exp (z * ↑(Recon.Partition.action (face P U))) *
        (weight P β U : ℂ) ∂linkMeasure b.n := by
  cases P
  · change (∫ U, complexGauge false (β+z) U * vacuum U 0 ∂linkMeasure b.n) = _
    apply integral_congr_ae
    exact .of_forall fun U => by
      dsimp only
      rw [complex_shift,mul_assoc,←vacuum_density_A]
      rfl
  change (∫ U, complexGauge true (β+z) U * Magnetic.berezin U 0 1 ∂linkMeasure b.n) = _
  apply integral_congr_ae
  exact .of_forall fun U => by
    dsimp only
    rw [complex_shift,mul_assoc,←vacuum_density_P]
    rfl

theorem centered (b : Geometry) (P : Bool) (β : ℝ) (z : ℂ) :
    Complex.exp (-z*(6*(b.n:ℂ)^4)) * partition P b.n (β+z) =
    ∫ U, Complex.exp (-z*(deficit P U : ℂ)) * (weight P β U : ℂ) ∂linkMeasure b.n := by
  rw [shifted_integral b,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun U => ?_)
  dsimp only
  rw [← mul_assoc (Complex.exp _),← Complex.exp_add,deficit]
  push_cast
  ring_nf

end ExactContacts.Curvature
