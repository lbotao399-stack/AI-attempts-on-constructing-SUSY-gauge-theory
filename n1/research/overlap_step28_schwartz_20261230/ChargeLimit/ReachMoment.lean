import ChargeLimit.ReachDistance
import ChargeLimit.ReachSeries

/-! Exponential rows have uniform absolute moments of all orders, including after restriction. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.LocalResponse

open Chart (Near Index Bounds)
variable {N : ℕ+} {c : SU2 → ℝ} {n d : ℕ} {x y z : Index N} {p q r : ℝ}

def shell (x : Index N) (n : ℕ) := Finset.univ.filter fun y => steps x y = n

lemma shell_card (x : Index N) (n : ℕ) :
    (shell x n).card ≤ 12 * (2*n+1)^4 := by
  refine (Finset.card_le_card (t:=Chart.cube x n) ?_).trans (Chart.growth _ _)
  intro y hy
  rw [← (Finset.mem_filter.mp hy).2]
  exact (near x y).mem

lemma shell_sum (hq : 0 ≤ q) (k : ℕ) (x : Index N) (n : ℕ) :
    ∑ y ∈ shell x n, (steps x y:ℝ)^k * q ^ steps x y ≤ budget q k n := by
  have he : ∑ y ∈ shell x n, (steps x y:ℝ)^k * q ^ steps x y =
      ∑ _y ∈ shell x n, (n:ℝ)^k * q^n :=
    Finset.sum_congr rfl fun _ h => by rw [(Finset.mem_filter.mp h).2]
  rw [he,Finset.sum_const,nsmul_eq_mul]
  apply le_trans _ (budget_le hq k n)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast shell_card x n

lemma sum (hq : 0 ≤ q) (hq' : q < 1) (k : ℕ) (x : Index N) :
    ∑ y, (steps x y:ℝ)^k * q ^ steps x y ≤ total q k := by
  let S := Finset.univ.image (steps x)
  have h (i) (hi : i ∈ Finset.univ) : steps x i ∈ S := Finset.mem_image_of_mem _ hi
  rw [← Finset.sum_fiberwise_of_maps_to h]
  refine (Finset.sum_le_sum (s:=S) fun n _ => shell_sum hq k x n).trans ?_
  exact (series hq hq' k).sum_le_tsum S (fun _ _ => by unfold budget; positivity)

lemma restrict {E : Type} [Fintype E] (e : E ↪ Index N)
    {f : Index N → ℝ} (hf : ∀ y, 0 ≤ f y) :
    ∑ i, f (e i) ≤ ∑ y, f y := by
  rw [← Finset.sum_map]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hf _

theorem moments {E : Type} [Fintype E] (hq : 0 ≤ q) (hq' : q < 1) (k : ℕ)
    (x : Index N) (e : E ↪ Index N) :
    ∑ i, (steps x (e i):ℝ)^k * q ^ steps x (e i) ≤ total q k :=
  (restrict e (f:=fun y => (steps x y:ℝ)^k * q ^ steps x y)
    (fun _ => by positivity)).trans (sum hq hq' k x)

end ChargeLimit.LocalResponse
