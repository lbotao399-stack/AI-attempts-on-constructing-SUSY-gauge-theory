import ChargeLimit.ScreenRoot

/-! The first two polar equations differentiated at the actual free operator. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Screening

open Matrix
variable {N : ℕ+} {cut : Lattice N} {A : Tree.Links N}

abbrev W (cut : Lattice N) := wilson cut (1:GaugeField N)
abbrev H (cut : Lattice N) := hermitianWilson cut (1:GaugeField N)
abbrev D (cut : Lattice N) := overlap cut (1:GaugeField N)
abbrev R (cut : Lattice N) := root (H cut) (D cut)
abbrev V (cut : Lattice N) := unit (D cut)

def Along (cut : Lattice N) (A : Tree.Links N) (B C : FieldOp N) :=
  Jet (fun t => wilson cut (Tree.lift A t)) (W cut) B C

structure Equations (cut : Lattice N) (B C X Y F G : FieldOp N) : Prop where
  first : X * R cut + R cut * X =
    grading N * B * H cut + H cut * (grading N * B)
  second : Y * R cut + X * X + R cut * Y =
    grading N * C * H cut + grading N * B * (grading N * B) + H cut * (grading N * C)
  vertex : ((2:ℝ) • F) * R cut + V cut * X = B
  contact : ((2:ℝ) • G) * R cut + ((2:ℝ) • F) * X + V cut * Y = C


theorem equations {B C : FieldOp N} (a : Along cut A B C) :
    ∃ X Y, Equations cut B C X Y (linear cut A) (quadratic cut A) := by
  have hj := (Jet.const (grading N)).mul a
  simp only [Matrix.zero_mul,zero_add] at hj
  have vj := ((expansion cut A).smul 2).sub (Jet.const (1:FieldOp N))
  simp only [sub_zero] at vj
  have rj := ((Jet.const (grading N)).mul vj).mul hj
  have hr := rj.mul rj
  have hv := vj.mul rj
  have hr' := hr.congr (g:=fun t => hermitianWilson cut (Tree.lift A t) *
      hermitianWilson cut (Tree.lift A t)) (by
    filter_upwards [regular A] with t ht
    exact (polar cut ht).1)
  have hv' := hv.congr (g:=fun t => wilson cut (Tree.lift A t)) (by
    filter_upwards [regular A] with t ht
    exact (polar cut ht).2)
  obtain ⟨_,e₁,e₂⟩ := hr'.unique (hj.mul hj)
  obtain ⟨_,e₃,e₄⟩ := hv'.unique a
  exact ⟨_,_,e₁,e₂,e₃,e₄⟩

end ChargeLimit.Screening
