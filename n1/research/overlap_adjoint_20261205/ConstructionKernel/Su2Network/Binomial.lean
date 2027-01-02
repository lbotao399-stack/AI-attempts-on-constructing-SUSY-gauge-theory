import Su2Network.Telescoping

/-! The original sign coefficients are bounded by one. The power difference estimate controls their full sum, with exponential weights on the actual chart labels. -/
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

open ActualU1PolarityConvergenceU01

variable {I : Type} [Fintype I] {d : Window}
    {x : I → Site n} {A : ℕ → Chart n → Matrix I I ℂ} {b : ℕ → ℝ} {C : ℝ}
    {G : Chart n → Matrix I I ℂ}

theorem charged_sum (a : ℕ → ℂ) (ha : ∀ k, ‖a k‖ ≤ 1)
    (h : ∀ k, Rows d x x (A k) (b k)) (hb : HasSum b C)
    (he : ∀ u, Inside d.radius u → HasSum (fun k => a k • A k u) (G u))
    [Nonempty I] : Rows d x x G C := by
  rw [← hb.tsum_eq]
  refine Rows.sum (F:=fun k u => a k • A k u) (fun k => ((h k).scale _).mono ?_) hb.summable he
  have ht := h k
  obtain ⟨p,hp,hl⟩ := ht
  exact mul_le_of_le_one_left ((Finset.sum_nonneg (fun _ _ =>
    (hp (Classical.arbitrary I) _).nonneg)).trans (hl _)) (ha k)

def radical (A : Op n) := ∑' k : ℕ, (signCoeff k : ℂ) • A^k

theorem radical_charge (k : ℕ) : ‖(signCoeff k : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (signCoeff_nonneg k)]
  exact signCoeff_le_one _

theorem decay_sum (C : ℝ) :
    HasSum (fun k : ℕ => C * (2047/2048:ℝ)^k) (C*2048) := by
  have he := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 2047/2048)
    (by norm_num : (2047/2048:ℝ) < 1)).mul_left C
  norm_num at he
  exact he

variable [NeZero n] {P : Chart n → Op n} {B : Op n} {ε : ℝ}

theorem binomial_difference (hc : 0 ≤ C) (he : 0 ≤ ε) (hs : 4096*C*ε ≤ 1)
    (hb : ∀ k : ℕ, FineRows d (fun _ => B^k) (C * (1023/1024)^k))
    (ha : FineRows d (fun u => P u - B) ε)
    (h₀ : ‖B‖ ≤ 1023/1024) (h₁ : ∀ u, Inside d.radius u → ‖P u‖ ≤ 1023/1024) :
    FineRows d (fun u => radical (P u) - radical B) (4096*C^2*ε*2048) := by
  apply charged_sum (fun k => (signCoeff k:ℂ)) radical_charge
    (A:=fun k u => P u ^ k - B^k)
    (fun k => (row_perturb hc he hs hb ha k).2) (decay_sum _)
  intro u hu
  simp_rw [smul_sub]
  exact (binomial_sum _ (h₁ u hu)).1.hasSum.sub (binomial_sum _ h₀).1.hasSum

theorem binomial_base (hc : 0 ≤ C)
    (hb : ∀ k : ℕ, FineRows d (fun _ => B^k) (C * (1023/1024)^k))
    (h₀ : ‖B‖ ≤ 1023/1024) :
    FineRows d (fun _ => radical B) (C*2048) := by
  refine charged_sum (fun k => (signCoeff k:ℂ)) radical_charge
    (A:=fun k _ => B^k) (fun k => (hb k).mono ?_) (decay_sum _)
    (fun _ _ => (binomial_sum _ h₀).1.hasSum)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) k) hc

end XuGap.Su2Construction.Network
end
