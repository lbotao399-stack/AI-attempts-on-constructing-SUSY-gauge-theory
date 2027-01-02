import Su2Network.Background

/-! The perturbed slack powers are summed by an ordered telescoping expansion with a single distinguished perturbation. The background powers are charged before taking absolute values. -/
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

theorem telescope {R : Type} [Ring R] (A B : R) (k : ℕ) :
    A^k - B^k = ∑ j ∈ Finset.range k, B^j * (A-B) * A^(k-1-j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ',Nat.add_sub_cancel,Nat.sub_zero,pow_zero,one_mul,
      show A^(k+1)-B^(k+1) = B*(A^k-B^k) + (A-B)*A^k by
        rw [pow_succ',pow_succ' B]; noncomm_ring, ih, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ',show k-(j+1)=k-1-j by omega]
    simp only [mul_assoc]

theorem mix (k : ℕ) :
    (∑ j ∈ Finset.range k, (1023/1024:ℝ)^j * (2047/2048)^(k-1-j)) ≤
      2048 * (2047/2048:ℝ)^k := by
  have h := geom_sum₂_mul (1023/1024:ℝ) (2047/2048) k
  linarith [show 0 ≤ (1023/1024:ℝ)^k by positivity]

theorem mix_cost (C ε : ℝ) (he : 0 ≤ ε) (k : ℕ) :
    (∑ j ∈ Finset.range k, (C * (1023/1024)^j * ε) *
       (2*C * (2047/2048)^(k-1-j))) ≤ 4096*C^2*ε * (2047/2048)^k := by
  have hh := mul_le_mul_of_nonneg_left (mix k) (by positivity : 0 ≤ 2*C^2*ε)
  rw [Finset.mul_sum] at hh
  convert hh using 1
  · apply Finset.sum_congr rfl
    intro i _
    ring
  ring

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] [NeZero n]
    {x : I → Site n} {d : Window} {A : Chart n → Matrix I I ℂ} {B : Matrix I I ℂ}
    {C ε : ℝ}

theorem row_perturb (hc : 0 ≤ C) (he : 0 ≤ ε) (hs : 4096*C*ε ≤ 1)
    (hb : ∀ k : ℕ, Rows d x x (fun _ => B^k) (C * (1023/1024)^k))
    (ha : Rows d x x (fun u => A u - B) ε) (k : ℕ) :
    Rows d x x (fun u => A u ^ k) (2*C * (2047/2048)^k) ∧
    Rows d x x (fun u => A u ^ k - B^k) (4096*C^2*ε * (2047/2048)^k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hu : Rows d x x (fun u => A u ^ k - B^k) (4096*C^2*ε * (2047/2048)^k) := by
      simp_rw [telescope (A _) B k]
      apply Rows.mono _ (mix_cost _ _ he k)
      apply Rows.finset (F:=fun j u => B^j * (A u - B) * A u ^ (k-1-j))
      intro j hj
      have hj' := Finset.mem_range.mp hj
      exact ((hb j).mul ha).mul (ih (k-1-j) (by omega)).1
    refine ⟨?_,hu⟩
    have hp : C*(1023/1024)^k ≤ C*(2047/2048)^k := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) (by norm_num) k) hc
    have hq := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hc)
      (by positivity : 0 ≤ (2047/2048:ℝ)^k)
    apply ((hu.add (hb k)).congr (G:=fun u => A u ^ k) (fun u _ => sub_add_cancel _ _)).mono
    linarith

end XuGap.Su2Construction.Network
end
