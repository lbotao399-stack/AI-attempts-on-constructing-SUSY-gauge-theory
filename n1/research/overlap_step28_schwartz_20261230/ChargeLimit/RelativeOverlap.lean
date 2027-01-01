import ChargeLimit.RelativeBinomial
import ChargeLimit.TailStrict
import ChargeLimit.TailCliff

/-! Perturbation of the full massless operator, also for complex Wilson variations. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Relative

open Matrix
open Propagator (Free Clean green flat)
open Schatten (hs)
variable {N : ℕ+} {cut : Lattice N} {A B C D E F X Y : FieldOp N} {a b c : ℝ}

variable {r : Icc (0:ℝ) 1}

open YM.CF
attribute [local instance] YM.CF.opCStarAlgebra

abbrev core (cut : Lattice N) := hermitianWilson cut (trivialField N)

def dirac (A : FieldOp N) := (1/2:ℝ) • (1 + onSpin gammaFive * polarity A)

lemma physical {V : GaugeField N} (cut : Lattice N) (h : Regular V) :
    dirac (hermitianWilson cut V) = overlap cut V := by
  rw [dirac,polarity_is (Tail.safe cut h)]
  rfl

lemma cold (cut : Lattice N) : dirac (core cut) = flat cut := physical cut trivial_regular

lemma dirac_bound (h : Bound cut (A-core cut) (r.val/1024)) :
    Cost cut r (dirac A) (flat cut) 545 := by
  have he := sign (Propagator.wilson_free cut) (Tail.safe cut trivial_regular) h
  have hs := (Cost.free r (Propagator.spin_free cut gammaFive)).mul he
  rw [CStarRing.norm_of_mem_unitary (Tail.chir_unit N)] at hs
  rw [← cold]
  exact (((Cost.one cut r).add hs).real (1/2:ℝ)).mono (by norm_num)

theorem variation (h : Bound cut (A-core cut) (r.val/1024)) :
    Bound cut (dirac A - flat cut) (545 * r.val) := by
  refine (dirac_bound h).change.mono ?_
  rw [mul_comm (545:ℝ)]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (norm_nonneg _)) r.property.1

theorem linear (h : Bound cut (A-core cut) a) (ha : a ≤ 1/1024) :
    Bound cut (dirac A - flat cut) (558080 * a) := by
  let s : Icc (0:ℝ) 1 := ⟨1024*a,by constructor <;> linarith only [h.nonneg,ha]⟩
  have he : Bound cut (A-core cut) (s.val/1024) := h.mono (by dsimp [s]; linarith)
  exact (variation he).mono (by dsimp [s]; linarith)

end ChargeLimit.Relative
