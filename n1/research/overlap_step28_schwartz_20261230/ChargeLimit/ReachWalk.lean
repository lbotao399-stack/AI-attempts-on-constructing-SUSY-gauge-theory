import ChargeLimit.ReachMoment

/-! Factoring a geometric weight from paths through one or two free indices. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.LocalResponse

open Chart (Near Index Bounds)
variable {N : ℕ+} {c : SU2 → ℝ} {n d : ℕ} {x y z : Index N} {p q r : ℝ}
variable {a b : Index N}

lemma path_two (hp : 0 ≤ p) (hp' : p < 1) (e : q = p^2) (x y a : Index N) :
    q ^ steps x a * q ^ steps y a ≤ p ^ steps x y * p ^ steps x a := by
  have h := triangle x a y
  rw [comm a y] at h
  rw [← pow_add,e,← pow_mul,← pow_add]
  exact pow_le_pow_of_le_one hp hp'.le (by omega)

lemma path_three (hp : 0 ≤ p) (hp' : p < 1) (e : q = p^2) (x y a b : Index N) :
    q ^ steps x a * q ^ steps a b * (q ^ steps y b * q ^ steps b a) ≤
      p ^ steps x y * (p ^ steps x a * p ^ steps y b) := by
  have h := triangle x a y
  have h' := triangle a b y
  rw [comm b y] at h'
  simp only [e,← pow_add,← pow_mul]
  exact pow_le_pow_of_le_one hp hp'.le (by omega)

lemma row {E : Type} [Fintype E] (hp : 0 ≤ p) (hp' : p < 1)
    (x : Index N) (e : E ↪ Index N) : ∑ i, p ^ steps x (e i) ≤ total p 0 := by
  simpa using moments hp hp' 0 x e

lemma rows {E : Type} [Fintype E] (hp : 0 ≤ p) (hp' : p < 1)
    (x y : Index N) (e : E ↪ Index N) :
    ∑ i, ∑ j, p ^ steps x (e i) * p ^ steps y (e j) ≤ (total p 0)^2 := by
  simp only [← Finset.mul_sum,← Finset.sum_mul]
  rw [sq]
  exact mul_le_mul (row hp hp' x e) (row hp hp' y e)
    (Finset.sum_nonneg fun _ _ => by positivity) (total_nonneg hp _)

end ChargeLimit.LocalResponse
