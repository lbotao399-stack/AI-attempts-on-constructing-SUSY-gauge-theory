import Su2Schur.OpenSeries

/-! Reserve half the exponential decay for summation from a fixed link to the input endpoint. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Schur
open XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

open XuGap.Su2Construction.Weighted XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Network
open CliffordAlgebra
variable {n l : ℕ}


def markedDegree (x y : Site n) (F : Chart n → ℂ) (s : ℝ) (a : Label n) (k : ℕ) : ℝ :=
  (∑ v : Fin k → Label n, ‖vertex F v‖ *
    (if a ∈ List.ofFn v then Real.exp (s * route x y (List.ofFn v)) else 0)) / k.factorial

theorem markedDegree_nonneg (x y : Site n) (F : Chart n → ℂ) (s : ℝ) (a : Label n) (k : ℕ) :
    0 ≤ markedDegree x y F s a k := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Finset.sum_nonneg
  intro v _
  split <;> positivity

def decay (s : ℝ) (x : Site n) (a : Label n) := Real.exp (-s * Network.length a.1.1 x)

theorem marked_degree_le [NeZero n] (x y : Site n) (F : Chart n → ℂ)
    {s : ℝ} (hs : 0 < s) (a : Label n) (k : ℕ) :
    markedDegree x y F (s/2) a k ≤ decay (s/2) x a * openDegree x y F s k := by
  rw [markedDegree,openDegree,← mul_div_assoc,Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro v _
  rw [mul_left_comm (decay _ _ _)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [decay,← Real.exp_add]
  split
  next h =>
    have he : (Network.length a.1.1 x : ℝ) ≤ route x y (List.ofFn v) :=
      Nat.cast_le.mpr ((route_lower _ _ _).2 a h)
    apply Real.exp_le_exp.mpr
    nlinarith
  exact (Real.exp_pos _).le

/-- Absolute convergence and bound for the degree series on a closed polydisc. -/
def Budget (r b : ℝ) (f : ℕ → ℝ) : Prop :=
  (∀ k, 0 ≤ f k) ∧ Summable (fun k => f k * r^k) ∧ (∑' k, f k * r^k) ≤ b

variable {r b c : ℝ} {f : ℕ → ℝ}

theorem Budget.weaken (h : Budget r b f) (hc : b ≤ c) : Budget r c f :=
  ⟨h.1,h.2.1,h.2.2.trans hc⟩

theorem Budget.total {I : Type} [Fintype I] {F : I → ℕ → ℝ} {p : I → ℝ}
    (h : ∀ i, Budget r (p i) (F i)) : Budget r (∑ i, p i) (fun k => ∑ i, F i k) := by
  refine ⟨fun k => Finset.sum_nonneg fun i _ => (h i).1 k,?_⟩
  have hs (i : I) (_ : i ∈ Finset.univ) := (h i).2.1
  simp only [Finset.sum_mul]
  exact ⟨summable_sum hs,(Summable.tsum_finsetSum hs).le.trans (Finset.sum_le_sum fun i _ => (h i).2.2)⟩

theorem Budget.tail (h : Budget r b f) (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) (hs : t ≤ r) (k : ℕ) :
    Summable (fun j => f (j+k) * t^(j+k)) ∧
    (∑' j, f (j+k) * t^(j+k)) ≤ b * (t/r)^k :=
  series_tail h.1 hr ht hs h.2.1 h.2.2 k

theorem Budget.degree (h : Budget r b f) (hr : 0 < r) (k : ℕ) : f k ≤ b/r^k := by
  rw [le_div_iff₀ (pow_pos hr k)]
  exact (h.2.1.le_tsum k (fun j _ => mul_nonneg (h.1 j) (pow_nonneg hr.le j))).trans h.2.2

variable [NeZero n] {d : Window} {x y : Site n} {F : Chart n → ℂ}

theorem marked_budget (h : Expands d x y F b) (a : Label n) :
    Budget d.radius (decay (d.rate/2) x a * b) (markedDegree x y F (d.rate/2) a) := by
  obtain ⟨_,_,hp,hb⟩ := open_budget h
  have hh (k : ℕ) : markedDegree x y F (d.rate/2) a k * d.radius^k ≤
      decay (d.rate/2) x a * (openDegree x y F d.rate k * d.radius^k) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (marked_degree_le x y F d.rate_pos a k)
      (pow_nonneg d.radius_pos.le _)
  have ht := Summable.of_nonneg_of_le (fun k => mul_nonneg (markedDegree_nonneg _ _ _ _ _ _)
    (pow_nonneg d.radius_pos.le k)) hh (hp.mul_left _)
  refine ⟨markedDegree_nonneg _ _ _ _ _,ht,(ht.tsum_le_tsum hh (hp.mul_left _)).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le

end XuGap.Su2Construction.Schur
end
