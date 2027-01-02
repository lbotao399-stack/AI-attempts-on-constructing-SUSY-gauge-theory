import Su2Network.Permutations

/-! Exact factorial normalization in the full rooted derivative norm, at every order and for repeated marks. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Network
open XuGap.Su2Construction.Scalar
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable {d : Window} {F : Chart n → ℂ} {b c : ℝ}

/-- Sum over all ordered link-generator lists of prescribed length containing the mark. -/
def rootedDegree (F : Chart n → ℂ) (s : ℝ) (a : Label n) (k : ℕ) : ℝ :=
  (∑ v : Fin k → Label n,
    ‖vertex F v‖ * (if a ∈ List.ofFn v then Real.exp (s * extent (List.ofFn v)) else 0))
    / k.factorial

theorem rooted_nonneg (F : Chart n → ℂ) (s : ℝ) (a : Label n) (k : ℕ) :
    0 ≤ rootedDegree F s a k := by
  apply div_nonneg _ (by positivity)
  apply Finset.sum_nonneg
  intro v _
  split <;> positivity

theorem order_bound (E : Expansion d F b c) (a : Label n) (k : ℕ) :
    rootedDegree F (d.rate/2) a k * d.radius^k ≤
       ∑ v : Fin k → Label n, ‖coefficient E ⟨k,v⟩‖ * marked d a ⟨k,v⟩ := by
  have hn : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [rootedDegree,div_mul_eq_mul_div,div_le_iff₀ hn,mul_comm _ (k.factorial:ℝ),Finset.sum_mul]
  apply le_trans _ (vertex_fee (marked d a) (marked_nonneg _ _) (marked_perm d a) E)
  apply Finset.sum_le_sum
  intro v _
  simp only [marked,toll,letters]
  split <;> exact le_of_eq (by ring)

theorem rooted_budget (E : Expansion d F b c) (a : Label n) :
    Summable (fun k => rootedDegree F (d.rate/2) a k * d.radius^k) ∧
    (∑' k, rootedDegree F (d.rate/2) a k * d.radius^k) ≤ c := by
  obtain ⟨hs,hb⟩ := grouped_mark E a
  have hh (k : ℕ) : rootedDegree F (d.rate/2) a k * d.radius^k ≤
       ∑' v : Fin k → Label n, ‖coefficient E ⟨k,v⟩‖ * marked d a ⟨k,v⟩ := by
    rw [tsum_fintype]
    exact order_bound E a k
  have ht := Summable.of_nonneg_of_le (fun k => mul_nonneg (rooted_nonneg _ _ _ _)
    (pow_nonneg d.radius_pos.le k)) hh hs.sigma
  exact ⟨ht,(ht.tsum_le_tsum hh hs.sigma).trans (hs.tsum_sigma.symm.le.trans hb)⟩

theorem rooted_derivative (E : Expansion d F b c) (a : Label n) (k : ℕ) :
    (∑ v : Fin k → Label n, ‖vertex F v‖ *
      (if a ∈ List.ofFn v then Real.exp (d.rate/2 * extent (List.ofFn v)) else 0)) ≤
        k.factorial * c / d.radius^k := by
  obtain ⟨hs,hb⟩ := rooted_budget E a
  have ht := (hs.le_tsum k (fun j _ => mul_nonneg (rooted_nonneg _ _ _ _)
    (pow_nonneg d.radius_pos.le j))).trans hb
  have hn : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [rootedDegree,div_mul_eq_mul_div,div_le_iff₀ hn] at ht
  rwa [le_div_iff₀ (pow_pos d.radius_pos _),mul_comm _ c]

end XuGap.Su2Construction.Network
end
