import ChargeLimit.JetBoth

/-! Signed permutation expansion of the column replacement differential. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.LogDet

open Matrix
open scoped ContDiff
variable {I : Type} [Fintype I] [DecidableEq I] {H G : ℝ → Matrix I I ℝ}
  {A B : Matrix I I ℝ} {t : ℝ}

def Has (H : ℝ → Matrix I I ℝ) (A : Matrix I I ℝ) (t : ℝ) :=
  ∀ i j, HasDerivAt (fun s => H s i j) (A i j) t

def speed (H : ℝ → Matrix I I ℝ) (t : ℝ) : Matrix I I ℝ :=
  of fun i j => deriv (fun s => H s i j) t

omit [Fintype I] [DecidableEq I] in
lemma Has.unique (h : Has H A t) (g : Has H B t) : A = B :=
  Matrix.ext fun i j => (h i j).unique (g i j)

lemma column (A B : Matrix I I ℝ) (i : I) (σ : Equiv.Perm I) :
    (∏ j, A.updateCol i (fun k => B k i) (σ j) j) =
    (∏ j ∈ Finset.univ.erase i, A (σ j) j) * B (σ i) i := by
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),updateCol_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj => updateCol_ne (Finset.mem_erase.mp hj).1

lemma replacement (A B : Matrix I I ℝ) :
    ∑ i, (A.updateCol i (fun k => B k i)).det = (A.adjugate * B).trace := by
  rw [trace]
  apply Finset.sum_congr rfl
  intro i _
  rw [← cramer_apply,cramer_eq_adjugate_mulVec]
  rfl

end ChargeLimit.LogDet
