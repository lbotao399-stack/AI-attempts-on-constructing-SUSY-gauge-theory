import ExactContacts.MovingPack

/-!
# From a positive fraction of disjoint patches to the entire volume
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

theorem exp_avg {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    Real.exp (avg f) ≤ avg (fun i => Real.exp (f i)) := by
  have a (i : ι) : f i+(1-avg f) ≤ Real.exp (-(avg f)) * Real.exp (f i) := by
    rw [←Real.exp_add]
    linarith only [Real.add_one_le_exp (-(avg f)+f i)]
  have v := avg_mono a
  rw [avg_add,avg_const,avg_constant,Real.exp_neg,←div_eq_inv_mul,
    le_div_iff₀ (Real.exp_pos _),add_sub_cancel,one_mul] at v
  exact v

theorem packing_exp {K : ℕ} {T : Finset (Site n)} (g h : Site n → ℝ)
    (c : n^4 ≤ T.card * (K^2+1)) (a : ∀ i, 0 ≤ g i) (b : ∀ i, 0 ≤ h i) :
    Real.exp ((∑ i, g i)/((K:ℝ)^2+1)) ≤ Real.exp (∑ i, h i) *
      avg (fun y => Real.exp (∑ x ∈ slidePack T y, (g x - h x))) := by
  let v := fun y => ∑ x ∈ slidePack T y, g x
  have f : (∑ i, g i)/((K:ℝ)^2+1) ≤ avg v := by
    have j : 0 < n := NeZero.pos _
    rw [avg,show Fintype.card (Site n) = n^4 by simp [Site]; ring]
    unfold v
    rw [slide_sum,div_le_div_iff₀ (by positivity) (by positivity)]
    have r : ((n^4:ℕ):ℝ) ≤ T.card*((K:ℝ)^2+1) := by exact_mod_cast c
    exact (mul_le_mul_of_nonneg_left r (Finset.sum_nonneg fun i _ => a i)).trans_eq (by ring)
  refine ((Real.exp_le_exp.mpr f).trans (exp_avg v)).trans ?_
  rw [←avg_constant]
  apply avg_mono
  intro y
  dsimp only [v]
  rw [←Real.exp_add,Real.exp_le_exp,Finset.sum_sub_distrib]
  have l := Finset.sum_le_sum_of_subset_of_nonneg (f:=h) (Finset.subset_univ (slidePack T y))
    (fun i _ _ => b i)
  linarith only [l]

end ExactContacts.Fluctuation
