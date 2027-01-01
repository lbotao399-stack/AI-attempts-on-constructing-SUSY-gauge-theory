import ChargeLimit.ProbeTwist

/-! Integration of the four genuine rotations after exact Haar translation. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Laplace.Probe

open scoped ContDiff

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord Face faces)
open Chart (Box field slot link)
open Tree (Mat Vec)
open FreeHessian (shifted readL)
variable {N : ℕ+} {β r R s C K D κ : ℝ} {c : SU2 → ℝ} {X W : Chart.Field N}
  {V : GaugeField N} {Y : Links (Free N)} {p : Face N}
open Gibbs (m m_pos distSq dist_nonneg)
variable {H : Force.Collar c}


open Thermal.Model (twist twist_law)
open Fluctuation (center)

def averaged (H : Force.Collar c) (β : ℝ) (X : Chart.Field N) (Y : Links (Free N)) :=
  (turns N).avg (raw H β Y) X

lemma represents (H : Force.Collar c) (β : ℝ) (h : field X = fill V (center V)) (i : Spins) :
    Integrable (fun Y => raw H β Y ((turns N).act i X)) (law (Free N)) ∧
    (∫ Y, raw H β Y ((turns N).act i X) ∂law (Free N)) = normMass β c V := by
  have ht := (Haar.left (center V)).comp (twist_law (group i) N)
  have he := integral_map (μ:=law (Free N)) ht.measurable.aemeasurable
    (int_cont β H.valid V).aestronglyMeasurable
  rw [ht.map_eq] at he
  simp only [turn_raw (centered h),raw_at h H]
  constructor
  · exact (ht.integrable_comp_of_integrable (int_ok β H.valid V)).const_mul _
  rw [integral_const_mul,normMass]
  exact congrArg (_ * ·) he.symm

theorem average_eq (H : Force.Collar c) (β : ℝ) (h : field X = fill V (center V)) :
    Integrable (averaged H β X) (law (Free N)) ∧
    (∫ Y, averaged H β X Y ∂law (Free N)) = normMass β c V := by
  have hi := fun i => (represents H β h i).1
  unfold averaged Turns.avg mean
  constructor
  · exact (integrable_finsetSum _ (fun i _ => hi i)).div_const _
  rw [integral_div,integral_finsetSum _ (fun i _ => hi i)]
  simp only [fun i => (represents H β h i).2,Finset.sum_const,Finset.card_univ,
    show Fintype.card Spins = 4 by decide,nsmul_eq_mul,Nat.cast_ofNat]
  ring

def secant (β : ℝ) (c : SU2 → ℝ) (V : GaugeField N) (t : ℝ) :=
  slope (normMass β c V) (partition β c (1:GaugeField N)) t

def quotient (H : Force.Collar c) (β : ℝ) (X : Chart.Field N) (t : ℝ)
    (Y : Links (Free N)) := slope (averaged H β X Y) (raw H β Y 0) t

theorem quotient_eq (H : Force.Collar c) (β t : ℝ) (h : field X = fill V (center V)) :
    Integrable (quotient H β X t) (law (Free N)) ∧
    (∫ Y, quotient H β X t Y ∂law (Free N)) = secant β c V t := by
  obtain ⟨hi,he⟩ := average_eq H β h
  unfold quotient slope
  simp only [raw_zero]
  exact ⟨(hi.sub (int_ok β H.valid (1:GaugeField N))).div_const _,by
    rw [integral_div,integral_sub hi (int_ok β H.valid (1:GaugeField N)),he]; rfl⟩

end ChargeLimit.Laplace.Probe
