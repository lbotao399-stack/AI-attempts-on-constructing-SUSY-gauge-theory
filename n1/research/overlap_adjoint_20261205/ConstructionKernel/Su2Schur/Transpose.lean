import Su2Schur.Blocks
import Su2Schur.Endpoint

/-! The coefficients are bounded in both orders on complex links using ordinary transpose. -/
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


theorem skew_rows {I : Type} [Fintype I] {x : I → Site n} {F : Chart n → Matrix I I ℂ}
    {d : Window} {b : ℝ} (h : Network.Rows d x x F b)
    (hs : ∀ u, Inside d.radius u → (F u)ᵀ = -(F u)) :
    Network.Rows d x x (fun u => (F u)ᵀ) b := by
  have hk := h.scale (-1)
  rw [norm_neg,norm_one,one_mul] at hk
  apply hk.congr
  intro u hu
  rw [neg_one_smul,hs u hu]

variable [NeZero n] {β m M : ℝ} {U : Config (n*3)} {d : Window}

theorem transposed_blocks (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (hm : 0 ≤ m)
    (hM : m ≤ M) (hd : Room d M) {u : Chart (n*3)} (hu : Inside d.radius u) :
    (covariance m (move U u))ᵀ = -covariance m (move U u) ∧
    (chartResponse m (move U u))ᵀ =
      precision n * chartMean (move U u) * covariance m (move U u) ∧
    (chartReduced m (move U u))ᵀ = -chartReduced m (move U u) := by
  have hc : (covariance m (move U u))ᵀ = -covariance m (move U u) :=
    (complex_skew h hm hM hd hu).2.2
  refine ⟨hc,?_,?_⟩
  · rw [chartResponse,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,
      skew_precision,hc,Matrix.neg_mul,Matrix.neg_mul,Matrix.mul_neg,neg_neg]
  simp only [chartReduced,chartResponse,Matrix.transpose_sub,Matrix.transpose_mul,skew_precision,
    Matrix.transpose_transpose,hc,Matrix.neg_mul,Matrix.mul_neg,neg_neg,Matrix.mul_assoc,neg_sub_neg,neg_sub]

theorem transpose_rows (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (hm : 0 ≤ m) (hM : m ≤ M)
    (hd : Room d M) :
    Network.Rows d Network.root point (fun u => (chartResponse m (move U u))ᵀ)
      (responseCost d.rate) := by
  have ht := ((precision_rows d).mul (mean_rows U hd).1).mul (covariance_rows h hm hM hd)
  rw [show precisionCost * meanCost d.rate * covarianceCost d.rate = responseCost d.rate by
    unfold responseCost; ring] at ht
  exact ht.congr fun u hu => (transposed_blocks h hm hM hd hu).2.1.symm

structure BothOrders (d : Window) {I J : Type} [Fintype I] [Fintype J]
    (x : I → Site n) (y : J → Site n) (F : Chart n → Matrix I J ℂ) (b : ℝ) : Prop where
  direct : LocalKernel d x y F b
  reverse : LocalKernel d y x (fun u => (F u)ᵀ) b

theorem all_kernels (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (hm : 0 ≤ m) (hM : m ≤ M)
    (hd : Room d M) :
    BothOrders d point point (fun u => covariance m (move U u)) (covarianceCost d.rate) ∧
    BothOrders d point Network.root (fun u => chartResponse m (move U u)) (responseCost d.rate) ∧
    BothOrders d Network.root Network.root (fun u => chartReduced m (move U u)) (reducedCost d.rate) := by
  have hx := fine_positions (n*3)
  have hy := coarse_positions n
  have hc := covariance_rows h hm hM hd
  obtain ⟨hf,hg⟩ := block_rows h hm hM hd
  exact ⟨⟨free_endpoints hx hc,free_endpoints hx
    (skew_rows hc fun _ hu => (transposed_blocks h hm hM hd hu).1)⟩,
    ⟨free_endpoints hx hf,free_endpoints hy (transpose_rows h hm hM hd)⟩,
    ⟨free_endpoints hy hg,free_endpoints hy
    (skew_rows hg fun _ hu => (transposed_blocks h hm hM hd hu).2.2)⟩⟩

end XuGap.Su2Construction.Schur
end
