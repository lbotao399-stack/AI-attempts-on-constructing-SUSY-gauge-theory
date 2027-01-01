import ChargeLimit.ProbeStamp

/-! Fixed-size smooth functions giving the actual Wilson plaquette and its cutoff. -/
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


def slotValue (i : Fin 4) (z : Box × Panel) := (link (z.1 i)).val * restore (z.2 i)

def trace (z : Box × Panel) := Tree.realTrace
  ((slotValue 0 z * slotValue 1 z) * star (slotValue 2 z * slotValue 3 z))

def term (z : Box × Panel) := 1 - trace z / 2

def cut (H : Force.Collar c) (z : Box × Panel) := H.k (trace z)

lemma trace_smooth : ContDiff ℝ ∞ trace := by
  have h (i : Fin 4) : ContDiff ℝ ∞ (slotValue i) :=
    ((Chart.Bounds.links_all ∞).comp ((contDiff_apply ℝ _ i).comp contDiff_fst)).mul
      (restore_smooth.comp ((contDiff_apply ℝ _ i).comp contDiff_snd))
  exact Tree.realTrace.contDiff.comp (((h 0).mul (h 1)).mul
    ((starL' ℝ).contDiff.comp ((h 2).mul (h 3))))

lemma term_smooth : ContDiff ℝ ∞ term := contDiff_const.sub (trace_smooth.div_const _)

lemma cut_smooth (H : Force.Collar c) : ContDiff ℝ ∞ (cut H) := H.smooth.comp trace_smooth

lemma trace_actual (p : Face N) (X : Chart.Field N) (Y : Links (Free N)) :
    trace (readL p X,stamp p Y) =
      Force.tr (Force.loop p (field X * fill (1:GaugeField N) Y)) := by
  simp only [trace,slotValue,stamp,restore_group]
  rfl

lemma trace_base (p : Face N) (X : Chart.Field N) :
    trace (readL p X,0) = Force.tr (Force.loop p (field X)) := by
  simp only [trace,slotValue,Pi.zero_apply,restore_zero,mul_one]
  rfl

def cutoff (H : Force.Collar c) (Y : Links (Free N)) (X : Chart.Field N) :=
  ∏ p ∈ faces N, cut H (readL p X,stamp p Y)

lemma actual_cut (H : Force.Collar c) (Y : Links (Free N)) (X : Chart.Field N) :
    cutoff H Y X = wilsonWeight 0 c (field X * fill (1:GaugeField N) Y) := by
  rw [← Thermal.Model.cutoff_value H]
  simp only [cutoff,cut,trace_actual,Thermal.Model.cutoff,Thermal.Model.traceFace_value]

lemma actual (Y : Links (Free N)) (X : Chart.Field N) :
    (∑ p ∈ faces N, term (readL p X,stamp p Y)) = shifted X Y := by
  simp only [term,trace_actual]
  rfl

lemma base (X : Chart.Field N) :
    (∑ p ∈ faces N, term (readL p X,0)) = shifted X 1 := by
  simp only [term,trace_base,FreeHessian.shifted,Laplace.unit,mul_one]
  rfl

end ChargeLimit.Laplace.Probe
