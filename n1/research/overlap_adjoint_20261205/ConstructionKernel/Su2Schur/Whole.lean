import Su2Schur.Ball

/-! Uniform finite-family bound for the entire retained Grassmann polynomial on the determinant chart. -/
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


variable [NeZero n] {β m M h : ℝ} {U : Config (n*3)} {d : Window} {u : Chart (n*3)}
  {I : Type} [Fintype I]

def complexImage (m : ℝ) (Z : Links (n*3)) (hs : (covariance m Z)ᵀ = -covariance m Z)
    (q : Bra (Slot (n*3))) : Bra (Slot n) :=
  source hs (chartResponse m Z) q * Joint.weight (chartReduced m Z)

theorem image_actual (hg : U ∈ closure {V | gaugeDensity β V ≠ 0}) (m : ℝ)
    (hs : (covariance m (actual U))ᵀ = -covariance m (actual U)) (q : Bra (Slot (n*3))) :
    complexImage m (actual U) hs q = imagePolynomial hg m q := by
  obtain ⟨hc,hr,hd⟩ := physical_blocks U m
  unfold complexImage
  simp only [hr,hd]
  generalize covariance m (actual U) = A at hs hc ⊢
  subst A
  rfl

theorem chart_coefficients (hg : U ∈ closure {V | gaugeDensity β V ≠ 0}) (hm : 0 ≤ m)
    (hM : m ≤ M) (hd : Room d M) (hu : Inside d.radius u)
    (hh : 0 < h) (f : I → Test (Slot (n*3))) (v : I → ℝ) (hp : ∀ i, 0 ≤ v i)
    (o : ∀ s : Finset I, Fin s.card ≃ ↥s) :
    (∑ s ∈ Finset.univ.powerset, (∏ i ∈ s, v i) *
       exterior (spinSize (Slot n) hh)
         (complexImage m (move U u) (complex_skew hg hm hM hd hu).2.2
            (blade (fun j => f (o s j))))) ≤
    Real.exp ((Real.sqrt 20000 + h * 120000) * (∑ i, v i * len (f i)) +
      6 * (n:ℝ)^4 * h^2 * 720003) := by
  let W := Joint.weight (chartReduced m (move U u))
  let s := spinSize (Slot n) hh
  obtain ⟨hc,hr,he⟩ := chart_bounds hg hm hM hd hu
  obtain ⟨ha,ht,hi⟩ := complex_skew hg hm hM hd hu
  let P := source hi (chartResponse m (move U u))
  calc
    _ ≤ (∑ t ∈ Finset.univ.powerset, (∏ i ∈ t, v i) *
          exterior s (P (blade (fun j => f (o t j))))) * exterior s W := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun t _ => ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (exterior_mul _ _ _)
        (Finset.prod_nonneg (fun i _ => hp i))
    _ ≤ _ := by
      rw [Real.exp_add]
      refine mul_le_mul ?_ ?_ (nonnegative _ _) (Real.exp_pos _).le
      · apply (every_subset hh ht ha (chartResponse m (move U u)) f hp o).trans
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (add_le_add (Real.sqrt_le_sqrt hc) (mul_le_mul_of_nonneg_left hr hh.le))
          (Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (len_nonneg _)))
      exact (density_bound _ hh).trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left he (by positivity)))

end XuGap.Su2Construction.Schur
end
