import ChargeLimit.GXData

/-! Real two-parameter product and conjugation rules for the rectangular gradient and its adjoint. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.FiniteDet

open Matrix
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {f : ℝ → ℝ → Mat I J} {g : ℝ → ℝ → Mat J K}
  {D A B C : Mat I J} {T U V W : Mat J K}

lemma Data2.times {E : Type} [NormedRing E] [NormedAlgebra ℝ E]
    {f g : ℝ → ℝ → E} {d a b c t u v w : E} (hf : Data2 f d a b c) (hg : Data2 g t u v w) :
    Data2 (fun x y => f x y * g x y) (d*t) (a*t+d*u) (b*t+d*v) (c*t+b*u+(a*v+d*w)) := by
  have ha := hf.first.fun_mul hg.first
  have hb := hf.second.fun_mul hg.second
  have hc := (hf.cross.fun_mul hg.first).add (hf.first.fun_mul hg.cross)
  rw [hf.second.deriv,hg.second.deriv] at hc
  rw [hf.value,hg.value] at ha hb hc
  refine ⟨by rw [hf.value,hg.value],ha,hb,?_,hc.congr_of_eventuallyEq ?_⟩
  · filter_upwards [hf.near,hg.near] with x h k using h.mul k
  filter_upwards [hf.near,hg.near] with x h k using (h.hasDerivAt.fun_mul k.hasDerivAt).deriv

lemma Data2.entry [DecidableEq J] (hf : Data2 f D A B C) (i : I) (j : J) :
    Data2 (fun x y => f x y i j) (D i j) (A i j) (B i j) (C i j) :=
  hf.map (entryLinearMap ℝ ℂ i j).toContinuousLinearMap

lemma assemble [DecidableEq J] (h : ∀ i j, Data2 (fun x y => f x y i j) (D i j) (A i j) (B i j) (C i j)) :
    Data2 f D A B C := by
  have hh := Data2.total fun i => Data2.total fun j =>
    (h i j).map (Matrix.singleLinearMap ℝ i j).toContinuousLinearMap
  simpa only [LinearMap.coe_toContinuousLinearMap',singleLinearMap_apply,sum_sum_single] using! hh

lemma Data2.adj [DecidableEq I] [DecidableEq J] (hf : Data2 f D A B C) : Data2 (fun x y => (f x y)ᴴ) Dᴴ Aᴴ Bᴴ Cᴴ := by
  apply assemble
  intro i j
  exact (hf.entry j i).map Complex.conjCLE.toContinuousLinearMap

lemma Data2.mul [DecidableEq J] [DecidableEq K] (hf : Data2 f D A B C) (hg : Data2 g T U V W) :
    Data2 (fun x y => f x y * g x y) (D*T) (A*T+D*U) (B*T+D*V) (C*T+B*U+(A*V+D*W)) := by
  apply assemble
  intro i k
  simp only [Matrix.mul_apply,Matrix.add_apply,← Finset.sum_add_distrib]
  exact Data2.total fun j => (hf.entry i j).times (hg.entry j k)

end ChargeLimit.VectorLoop.FiniteDet
