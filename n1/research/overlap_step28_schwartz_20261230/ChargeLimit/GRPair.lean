import ChargeLimit.GXRegular

/-! Differentiate real paths through a two-mode holomorphic generating function. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.RealWave

open Matrix
open FiniteDet
variable {i j : Fin 4} {h m t : ℝ} {d : ℤ} {c : Root} {N : ℕ+}

abbrev Pair := ℂ × ℂ
variable {f : Pair → ℂ} {u v p : Pair}

def second (f : Pair → ℂ) := fderiv ℂ (fderiv ℂ f) 0

lemma travel (v : Pair) (x : ℝ) : HasDerivAt (fun t : ℝ => t • v) v x := by
  simpa only [one_smul] using (hasDerivAt_id' x).smul_const v

lemma along {r : ℝ → Pair} {x : ℝ} (hr : HasDerivAt r u x)
    (hf : DifferentiableAt ℂ f (r x)) :
    HasDerivAt (fun t => (f (r t)).re) (fderiv ℂ f (r x) u).re x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
    ((hf.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x hr)

lemma both (hf : ContDiffAt ℂ 2 f 0) (u v : Pair) :
    HasDerivAt (fun t : ℝ => (fderiv ℂ f (t • u) v).re) (second f u v).re 0 := by
  have ht := (hf.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
  have ha : HasDerivAt (fun t : ℝ => fderiv ℂ f (t • u)) (second f u) 0 := by
    have hh : HasFDerivAt (fderiv ℂ f) (second f) ((0:ℝ) • u) := by
      rw [zero_smul]
      exact ht.hasFDerivAt
    exact (hh.restrictScalars ℝ).comp_hasDerivAt 0 (travel u 0)
  let A := ContinuousLinearMap.apply ℂ ℂ v
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
    ((A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 ha)

lemma close (hf : ContDiffAt ℂ 2 f 0) (v : Pair) :
    ∀ᶠ x : ℝ in 𝓝 0, DifferentiableAt ℂ f (x • v) := by
  have hh := (travel v 0).continuousAt.tendsto
  rw [zero_smul] at hh
  exact hh.eventually ((hf.eventually (by decide)).mono fun _ h => h.differentiableAt (by norm_num))

def line (f : Pair → ℂ) (v : Pair) (t : ℝ) := (f (t • v)).re

lemma line_second (hf : ContDiffAt ℂ 2 f 0) (v : Pair) :
    deriv (deriv (line f v)) 0 = (second f v v).re := by
  refine ((both hf v v).congr_of_eventuallyEq ?_).deriv
  filter_upwards [close hf v] with x hx using (along (travel v x) hx).deriv

end ChargeLimit.VectorLoop.RealWave
