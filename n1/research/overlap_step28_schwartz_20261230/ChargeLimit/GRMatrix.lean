import ChargeLimit.GRPair

/-! Joint complex smoothness for rectangular amplitude matrices, the ghost inverse and relative log determinants. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.RealWave

open Matrix
open FiniteDet
variable {i j : Fin 4} {h m t : ℝ} {d : ℤ} {c : Root} {N : ℕ+}
variable {A B C : Type}
  {f g : Pair → Mat A B} {l : Pair → Mat B C} {a : Pair → Mat A A}

def Twice {A B : Type} (f : Pair → Mat A B) := ∀ i j, ContDiffAt ℂ 2 (fun x => f x i j) 0

lemma Twice.const (M : Mat A B) : Twice (fun _ => M) := fun _ _ => contDiffAt_const

lemma Twice.add (hf : Twice f) (hg : Twice g) : Twice (fun x => f x + g x) :=
  fun i j => (hf i j).add (hg i j)

lemma Twice.mul [Fintype B] (hf : Twice f) (hl : Twice l) : Twice (fun x => f x * l x) := by
  intro i k
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun j _ => (hf i j).mul (hl j k)

lemma Twice.scale (hf : Twice f) (z : ℂ) : Twice (fun x => z • f x) :=
  fun i j => contDiffAt_const.mul (hf i j)

lemma Twice.lift {M : Type} [DecidableEq M] {g : Pair → Mat (M × Sc) (M × Sc)}
    (hg : Twice g) : Twice (fun x => copies (g x)) := by
  intro i j
  simp only [copies,of_apply]
  split
  · exact hg _ _
  exact contDiffAt_const

variable [Fintype A] [DecidableEq A]

lemma Twice.matrix (ha : Twice a) : ContDiffAt ℂ 2 a 0 := by
  have ht := ContDiffAt.sum (s:=Finset.univ) fun i _ =>
    ContDiffAt.sum (s:=Finset.univ) fun j _ =>
      ((Matrix.singleLinearMap ℂ i j).toContinuousLinearMap.contDiff.contDiffAt.comp _ (ha i j))
  simpa only [Function.comp_def,LinearMap.coe_toContinuousLinearMap',singleLinearMap_apply,
    sum_sum_single] using! ht

lemma Twice.inv (ha : Twice a) (hn : (a 0).det ≠ 0) : Twice (fun x => (a x)⁻¹) := by
  have hu : IsUnit (a 0) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn)
  have h : ContDiffAt ℂ 2 (fun x => (a x)⁻¹) 0 := by
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    exact (contDiffAt_ringInverse ℂ hu.unit).comp (f:=a) 0 ha.matrix
  intro i j
  exact (entryLinearMap ℂ ℂ i j).toContinuousLinearMap.contDiff.contDiffAt.comp _ h

lemma Twice.det (ha : Twice a) : ContDiffAt ℂ 2 (fun x => (a x).det) 0 := by
  simp only [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => ha (σ i) i)

def relative (a : Pair → Mat A A) (x : Pair) := Complex.log ((a x).det / (a 0).det)

lemma Twice.relative (ha : Twice a) (hn : (a 0).det ≠ 0) :
    ContDiffAt ℂ 2 (RealWave.relative a) 0 := by
  have hh : (a 0).det / (a 0).det ∈ Complex.slitPlane := by simp [div_self hn]
  exact (Complex.contDiffAt_log hh).comp (f:=fun x => (a x).det / (a 0).det) 0 (ha.det.div_const _)

end ChargeLimit.VectorLoop.RealWave
