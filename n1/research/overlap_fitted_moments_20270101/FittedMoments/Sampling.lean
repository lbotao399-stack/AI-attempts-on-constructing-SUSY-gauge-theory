import FittedMoments.Raw

/-! The derivative roster is fixed by the label. Each Schwartz seminorm is taken before sampling on the changing position grid. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory
open LatticeGap LatticeDag LatticeDag.Ordered
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open OrderedIndex
open TwistedVacuum SeaDisk
open scoped ComplexOrder
open BoundaryWords ThermalWords PairedWords
open LatticeDag.Compact LatticeDag.BoundsSplit LatticeDag.FieldNodes LatticeDag.Xi
open LatticeGap.Xi
open OddVacuum
open LatticeDag.Symmetry LatticeDag.OneMap GoT
open scoped Matrix.L2OpNorm
namespace FittedMoments

variable {tr : Trajectory} {d i N : ℕ} {V : Label} {n : ℕ} [NeZero n] {a : ℝ}

def height (d : ℕ) (φ : Test) :=
  ∑ γ ∈ derivatives d, SchwartzMap.seminorm ℂ 0 0 (profile γ φ)

theorem height_nn (d : ℕ) (φ : Test) : 0 ≤ height d φ :=
  Finset.sum_nonneg fun _ _ => apply_nonneg _ _

theorem sample (tr : Trajectory) (i N d : ℕ) (φ : Test) :
    Sample tr i N (derivatives d) φ (height d φ) := by
  intro γ h x
  exact (SchwartzMap.norm_le_seminorm ℂ _ _).trans
    (Finset.single_le_sum (f:=fun q => SchwartzMap.seminorm ℂ 0 0 (profile q φ))
      (fun _ _ => apply_nonneg _ _) h)

theorem grid (R : Renormalization tr) (g : V ∈ Label.dim d)
    (U : Config (tr.size i N)) (φ : Test) (x : Site (tr.size i N)) :
    weighted 1 ((tr.a N ^ 4:ℂ) • (R.ren i N V).sum
      (fun γ P => profile γ φ (tr.pos i N x) • polyAt (tr.a N) U x P)) ≤
      tr.a N ^ 4 * (height d φ * fieldCap R i V d (fun _ => 1) N) := by
  rw [Finsupp.sum_of_support_subset _ (sampled_orders R g i N) _ (by simp),
    weighted_scale,norm_pow,Complex.norm_real,Real.norm_of_nonneg (tr.a_pos N).le]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (weighted_sum _ _ _).trans
  rw [fieldCap,Finset.mul_sum]
  refine Finset.sum_le_sum fun γ h => ?_
  rw [weighted_scale]
  exact mul_le_mul (sample tr i N d φ γ h x) (ren_estimate R i N g U x γ)
    (weighted_pos _ _) (height_nn d φ)

end FittedMoments

#print axioms FittedMoments.height_nn
#print axioms FittedMoments.sample
#print axioms FittedMoments.grid
