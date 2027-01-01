import ChargeLimit.ShellInverse

/-! Uniform absolute row tails for the actual inverse inside the Schur trace. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FreeHessian

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Chart (Bounds)
open Chart.Coordinates (Control weighted)
open Forest (linkSq)
variable {V : GaugeField N} {F G : Links (Free N)}

open Chart (Field Index Near mask unit hessian action diag line block massRow farRow far)
open Asymptotic.Gaussian (Axis basis matrix determinant)
open Fluctuation (energy center)
open LocalHaar (put)

variable {i j : I N} (L : Bounds c)

def awaySet (i : I N) (n : ℕ) := Finset.univ.filter fun j => ¬Near n (idx N i) (idx N j)

def tail (i : I N) (n : ℕ) := ∑ j ∈ awaySet i n, |inverse N i j|

lemma tail_le (i : I N) (n : ℕ) :
    tail i n ≤ 4 * farRow (kernel L N) (idx N i) n := by
  unfold tail
  simp_rw [entries L,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4),← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact restrict_le (fun j => |kernel L N (unit j) (idx N i)|)
    (fun _ => abs_nonneg _) _ _ (fun j hj =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2⟩)

theorem decay (hc : IsCutoff c) :
    ∃ M D q : ℝ, 0 < M ∧ 0 < D ∧ 0 < q ∧ q < 1 ∧ ∀ (N : ℕ+) (i : I N),
      (∑ j, |inverse N i j|) ≤ M ∧ ∀ n : ℕ, tail i n ≤ D * q^n := by
  obtain ⟨L⟩ := Chart.bounds hc
  obtain ⟨D,q,hd,hq,hq',he⟩ := L.rows_exp
  refine ⟨4*L.total,4*D,q,mul_pos (by norm_num) L.total_pos,by positivity,hq,hq',?_⟩
  intro N i
  refine ⟨row L i,fun n => (tail_le L i n).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (he N 0 0 L.zero_le L.origin (idx N i) n) (by norm_num)

end ChargeLimit.FreeHessian
