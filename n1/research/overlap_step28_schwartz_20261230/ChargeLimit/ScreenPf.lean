import ChargeLimit.ScreenTrace
import ChargeLimit.ScreenPhysical

/-! The Hessian of the oriented massless factor, at every period and every cut. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Screening

open Matrix
variable {N : ℕ+} {cut : Lattice N} {A : Tree.Links N}

open Thermal.Vacuum
open scoped ComplexOrder

def linear (cut : Lattice N) (A : Tree.Links N) := deriv (path cut A) 0
def quadratic (cut : Lattice N) (A : Tree.Links N) := quad (path cut A)

lemma expansion (cut : Lattice N) (A : Tree.Links N) :
    Jet (path cut A) (overlap cut 1) (linear cut A) (quadratic cut A) := by
  have h := jet (smooth cut A).1
  rwa [show path cut A 0 = overlap cut 1 by rw [path,(Tree.lifted A).cold]] at h

theorem curvature (cut : Lattice N) (A : Tree.Links N) :
    (↑(Thermal.Vacuum.curvature cut (Tree.lift A)) : ℂ) =
      pair (overlap cut 1)⁻¹ (linear cut A) (quadratic cut A) := by
  apply pf_trace (expansion cut A) _ (smooth cut A).2
  · filter_upwards [regular A] with t ht
    rw [path,← Relative.squared cut ht,← Complex.ofReal_pow,
      ← Complex.ofReal_log (sq_nonneg _),Real.log_pow,Complex.ofReal_mul,
      Complex.ofReal_natCast,logPf]
    norm_num
  · have h : 0 < (gluinoIntegral cut (1:GaugeField N) 0 0).re :=
      (Complex.lt_def.mp (gluino_free cut)).1
    rw [← Relative.squared cut (V:=1) trivial_regular,← Complex.ofReal_pow]
    exact Or.inl (by rw [Complex.ofReal_re]; positivity)

end ChargeLimit.Screening
