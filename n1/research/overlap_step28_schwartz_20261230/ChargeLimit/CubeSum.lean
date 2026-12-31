import ChargeLimit.CubeDistance

/-! Arbitrary joint tables. No distinction of the sites is needed. -/
noncomputable section
open Paper Filter Set MeasureTheory
open scoped Topology SchwartzMap
namespace ChargeLimit.Cubes
open Ordered
variable {N : ℕ+} {a : ℝ} {k : ℕ}


def step (a : ℝ) (F : (Fin k → Lattice N) → ℂ) (y : Points k) : ℂ :=
  ∑ x, (cell a (sample a x)).indicator (fun _ => F x) y

def sum (a : ℝ) (F : (Fin k → Lattice N) → ℂ) : ℂ :=
  ∑ x, (a:ℂ)^(4*k) * F x

lemma step_integrable (a : ℝ) (F : (Fin k → Lattice N) → ℂ) : Integrable (step a F) :=
  integrable_finsetSum _ fun _ _ => block_integrable _ _ _

theorem step_integral (ha : 0 < a) (F : (Fin k → Lattice N) → ℂ) :
    (∫ y, step a F y) = sum a F := by
  unfold step sum
  rw [integral_finsetSum _ (fun _ _ => block_integrable _ _ _)]
  exact Finset.sum_congr rfl fun _ _ => block_integral ha _ _

lemma step_value (ha : 0 < a) (F : (Fin k → Lattice N) → ℂ)
    {x : Fin k → Lattice N} {y : Points k} (h : y ∈ cell a (sample a x)) :
    step a F y = F x := by
  rw [step,Finset.sum_eq_single_of_mem x (Finset.mem_univ _),indicator_of_mem h]
  intro z _ hz
  exact indicator_of_notMem (fun h' => hz (unique ha h' h)) _

lemma step_zero (a : ℝ) (F : (Fin k → Lattice N) → ℂ) {y : Points k}
    (h : ∀ x : Fin k → Lattice N, y ∉ cell a (sample a x)) :
    step a F y = 0 :=
  Finset.sum_eq_zero fun x _ => indicator_of_notMem (h x) _

def quadrature (N : ℕ+) (a : ℝ) (f : Points k → ℂ) : ℂ :=
  sum (N:=N) a (f ∘ sample a)

end ChargeLimit.Cubes
