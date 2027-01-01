import ChargeLimit.NeumannMean

/-! Forward rates and their coordinate derivatives on the continuous chart. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Brascamp.Mesh

variable {I : Type} {n : ℕ+} {r h κ : ℝ}
variable {k l : Key I n} {x y : Space I} {i j : I}
variable [Fintype I] {F G : ℝ → Space I → ℝ} {f g : Space I → ℝ}
variable {V : Space I → ℝ} {m : I → ℝ} {v : Space I}

def density (V : Space I → ℝ) (x : Space I) := Real.exp (- V x)

def rate (V : Space I → ℝ) (j : I) (h : ℝ) (x : Space I) :=
  Real.exp (V x - V (move x h j))

def bend (V : Space I → ℝ) (i j : I) (h : ℝ) (x : Space I) :=
  (rate V j h x - rate V j h (move x h i)) / h^2

lemma entry (i j : I) (hv : ContDiffAt ℝ 2 V x) :
    partialAt (partialAt V i) j x = fderiv ℝ (fderiv ℝ V) x (axis i) (axis j) := by
  have hd := ((hv.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  unfold partialAt
  rw [(hd.clm_apply (hasFDerivAt_const (axis i) x)).fderiv]
  simpa using hv.isSymmSndFDerivAt (by simp) (axis j) (axis i)

omit [Fintype I] in
lemma rate_to (i : I) (hv : ContinuousAt V x) :
    Tendsto (fun p : ℝ × Space I => rate V i p.1 p.2) (approach x) (𝓝 1) := by
  simpa [rate,Function.comp_def] using ((hv.tendsto.comp (site x)).sub
    (hv.tendsto.comp (move_to i x))).rexp

lemma rate_deriv (i j : I) (s : ℝ) (hh : 0 < h)
    (ha : DifferentiableAt ℝ V (move x s i))
    (hb : DifferentiableAt ℝ V (move (move x s i) h j)) :
    HasDerivAt (fun t => rate V j h (move x t i))
      (-h * (rate V j h (move x s i) * delta (partialAt V i) j h (move x s i))) s := by
  have hu := line_deriv x i s
  have he := ((ha.hasFDerivAt.comp_hasDerivAt s hu).fun_sub
    (hb.hasFDerivAt.comp_hasDerivAt s (hu.add_const (h • axis j)))).exp
  convert he using 1
  · rfl
  simp only [delta,rate,partialAt,Function.comp_apply,move]
  field_simp
  ring

end ChargeLimit.Brascamp.Mesh
