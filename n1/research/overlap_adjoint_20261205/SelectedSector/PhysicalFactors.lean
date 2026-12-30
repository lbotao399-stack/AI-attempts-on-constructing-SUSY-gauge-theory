import SelectedSector.LocalFactors

/-! The point row first removes the quadrature volume in the
microscopic smear. The remaining power is one over a times its
square root, followed by one inverse spacing per difference. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open ActualFiniteSU2OverlapU01 ActualU1SourceWellDefinedU01 ActualU1AdmittedPolarityU01
open PositiveHistory
variable {r : FixedRegulator} {s : ActualU1ResidualStage}
open ActualMicroscopicRowsU01 ActualU1GaugeContinuityU01
variable {n : ℕ} [NeZero n]

structure Gluino where
  ds : List (Fin 4)
  α : Fin 4
  i : Fin 3

structure Curvature where
  ds : List (Fin 4)
  ρ : Fin 4
  σ : Fin 4
  i : Fin 3

variable (r : FixedRegulator) (x : ActualFiniteSU2OverlapU01.Site r.geometry.n)

def Gluino.raw (v : Gluino) : C(r.gaugeConfig,r.slots → ℂ) :=
  ⟨fun U j => ((r.spacing:ℂ)^4 * (r.spacing:ℂ)^v.ds.length)⁻¹ *
    spinDiffs U v.ds (x,v.α,v.i) j,continuous_pi fun j =>
    continuous_const.mul ((continuous_apply j).comp
      ((continuous_apply (x,v.α,v.i)).comp (spinDiffs_continuous v.ds)))⟩

theorem Gluino.scale (k : ℕ) :
    ((r.spacing^2 * Real.sqrt r.spacing:ℝ):ℂ) *
      ((r.spacing:ℂ)^4 * (r.spacing:ℂ)^k)⁻¹ =
      ((r.spacing:ℂ) * (Real.sqrt r.spacing:ℂ) * (r.spacing:ℂ)^k)⁻¹ := by
  have ha : (r.spacing:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr r.spacing_pos.ne'
  have hb : (Real.sqrt r.spacing:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr r.spacing_pos).ne'
  have hs : (Real.sqrt r.spacing:ℂ)^2 = (r.spacing:ℂ) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt r.spacing_pos.le]
  rw [Complex.ofReal_mul,Complex.ofReal_pow]
  field_simp
  ring_nf
  rw [hs]
  ring

theorem Gluino.physical (v : Gluino) (U : r.gaugeConfig) (j : r.slots) :
    physicalRow r (v.raw r x) U j =
      ((r.spacing:ℂ) * (Real.sqrt r.spacing:ℂ) * (r.spacing:ℂ)^v.ds.length)⁻¹ *
        spinDiffs U v.ds (x,v.α,v.i) j := by
  change ((r.spacing^2 * Real.sqrt r.spacing:ℝ):ℂ) *
    (((r.spacing:ℂ)^4 * (r.spacing:ℂ)^v.ds.length)⁻¹ * _) = _
  rw [← mul_assoc,Gluino.scale]

def Curvature.physical (v : Curvature) : C(r.gaugeConfig,ℂ) :=
  ⟨fun U => ((r.spacing:ℂ)^(2+v.ds.length))⁻¹ *
    cloverJet U v.ρ v.σ v.ds x v.i,
    continuous_const.mul (cloverJet_continuous _ _ _ _ _)⟩

#print axioms XuGap.SelectedSector.Gluino
#print axioms XuGap.SelectedSector.Curvature
#print axioms XuGap.SelectedSector.Gluino.raw
#print axioms XuGap.SelectedSector.Gluino.scale
#print axioms XuGap.SelectedSector.Gluino.physical
#print axioms XuGap.SelectedSector.Curvature.physical
end XuGap.SelectedSector
