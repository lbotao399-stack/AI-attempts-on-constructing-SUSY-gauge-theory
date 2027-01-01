import ChargeLimit.Periodic.Schwarz

/-! Entrywise differentiation of the finite complex operators. Inversion is taken only at a unit. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.WindowBound

open Matrix
variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
  [DecidableEq I] [DecidableEq J] [DecidableEq L] {t : ℂ}
  {F G : ℂ → Mat I J} {C : ℂ → Mat J L} {D : ℂ → Mat I I}

def Hol (F : ℂ → Mat I J) (t : ℂ) := ∀ i j, DifferentiableAt ℂ (fun x => F x i j) t

lemma Hol.op (hf : Hol F t) : DifferentiableAt ℂ F t := by
  have hv := DifferentiableAt.fun_sum (u:=Finset.univ) fun i _ =>
    DifferentiableAt.fun_sum (u:=Finset.univ) fun j _ =>
      ((Matrix.singleLinearMap ℂ i j).toContinuousLinearMap.differentiableAt.comp _ (hf i j))
  simpa only [Function.comp_def,LinearMap.coe_toContinuousLinearMap',singleLinearMap_apply,
    sum_sum_single] using! hv

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
lemma Hol.const (M : Mat I J) : Hol (fun _ => M) t := fun _ _ => differentiableAt_const _

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
lemma Hol.add (hf : Hol F t) (hg : Hol G t) : Hol (fun x => F x + G x) t :=
  fun i j => (hf i j).add (hg i j)

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
lemma Hol.scale (hf : Hol F t) (c : ℂ) : Hol (fun x => c • F x) t :=
  fun i j => (hf i j).const_mul c

omit [Fintype I] [Fintype L] [DecidableEq I] [DecidableEq J] [DecidableEq L] in
lemma Hol.mul (hf : Hol F t) (hc : Hol C t) : Hol (fun x => F x * C x) t := by
  intro i k
  simp only [Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun j _ => (hf i j).mul (hc j k)

lemma Hol.inv (hd : Hol D t) (hu : IsUnit (D t).det) : Hol (fun x => (D x)⁻¹) t := by
  have he := (Matrix.isUnit_iff_isUnit_det _).mpr hu
  have hv : DifferentiableAt ℂ (fun x => (D x)⁻¹) t := by
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    exact ((contDiffAt_ringInverse ℂ (n:=1) he.unit).differentiableAt (by norm_num)).comp
      (f:=D) t hd.op
  intro i j
  exact (entryLinearMap ℂ ℂ i j).toContinuousLinearMap.differentiableAt.comp t hv

lemma Hol.det (hd : Hol D t) : DifferentiableAt ℂ (fun x => (D x).det) t := by
  simp only [Matrix.det_apply']
  exact DifferentiableAt.fun_sum fun σ _ => differentiableAt_const _ |>.mul
    (DifferentiableAt.fun_finsetProd fun i _ => hd (σ i) i)

end ChargeLimit.VectorLoop.WindowBound
