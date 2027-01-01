import ChargeLimit.ScreenPf
import ChargeLimit.ScreenJetSum

/-! Two exact polar equations on regular links. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Screening

open Matrix
variable {N : ℕ+} {cut : Lattice N} {A : Tree.Links N}

def unit (D : FieldOp N) := (2:ℝ) • D - 1
abbrev grading (N : ℕ+) := onSpin (N:=N) gammaFive
def root (H D : FieldOp N) := grading N * unit D * H

lemma unit_eq (cut : Lattice N) (V : GaugeField N) :
    unit (overlap cut V) = grading N * cfc Real.sign (hermitianWilson cut V) := by
  rw [unit,overlap,smul_smul,show (2:ℝ)*(1/2)=1 by norm_num,one_smul,add_sub_cancel_left]

lemma grade_sq (N : ℕ+) : grading N * grading N = 1 := by
  rw [grading,spin_mul,five_sq,spin_one]

lemma root_eq (cut : Lattice N) (V : GaugeField N) :
    root (hermitianWilson cut V) (overlap cut V) =
      cfc Real.sign (hermitianWilson cut V) * hermitianWilson cut V := by
  rw [root,unit_eq,← mul_assoc,grade_sq,one_mul]

theorem polar (cut : Lattice N) {V : GaugeField N} (h : Regular V) :
    let R := root (hermitianWilson cut V) (overlap cut V)
    R * R = hermitianWilson cut V * hermitianWilson cut V ∧
    unit (overlap cut V) * R = wilson cut V := by
  have hs := Tail.safe cut h
  have hh := hs.polar_square
  rw [polarity_is hs] at hh
  have hc := (Commute.refl (hermitianWilson cut V)).cfc_real Real.sign
  dsimp only
  rw [root_eq,unit_eq]
  constructor
  · rw [mul_assoc,← mul_assoc (hermitianWilson cut V),hc.symm.eq,← mul_assoc,
      ← mul_assoc,hh,one_mul]
  · rw [mul_assoc,← mul_assoc (cfc _ _),hh,one_mul,hermitianWilson,← mul_assoc]
    change grading N * grading N * _ = _
    rw [grade_sq,one_mul]

end ChargeLimit.Screening
