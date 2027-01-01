import FittedMoments.Budget
import BoundaryWords.ScalarGrowth

/-! Use the physical word estimates at coefficient weight one, before any ordering or vacuum division. We keep the existing factorial allowance for compatibility. -/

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

theorem word_estimate (p : 0 < a) (U : Config n) (x : Site n) (l : List Factor) :
    weighted 1 (polyAt a U x (LatticeGap.word l)) ≤ wordCap a 1 l := by
  refine (word_bound p U x l).trans ?_
  rw [wordCap,Real.sqrt_one,inv_one,one_pow,mul_one]
  exact le_mul_of_one_le_left (mul_nonneg (by positivity) (letterProduct_nn l))
    (by exact_mod_cast Nat.factorial_pos l.length)

theorem raw_estimate (p : 0 < a) (U : Config n) (x : Site n) (P : Raw)
    (e : P ∈ rawDim d) :
    weighted 1 (polyAt a U x P) ≤ rawCap a 1 d P := by
  conv_lhs => rw [expand_raw P e,map_sum]
  apply (weighted_sum _ _ _).trans
  refine Finset.sum_le_sum fun l _ => ?_
  rw [map_smul,weighted_scale]
  exact mul_le_mul_of_nonneg_left (word_estimate p U x l) (norm_nonneg (coeffL l P))

theorem ren_estimate (R : Renormalization tr) (i N : ℕ) (h : V ∈ Label.dim d)
    (U : Config (tr.size i N)) (x : Site (tr.size i N)) (γ : List (Fin 4)) :
    weighted 1 (polyAt (tr.a N) U x (R.ren i N V γ)) ≤
      rawCap (tr.a N) 1 d (R.ren i N V γ) :=
  raw_estimate (tr.a_pos N) U x _ (LatticeDag.OneMap.polyDim_mono (Nat.sub_le _ _) (R.ren_dim i N d V h γ)).1

end FittedMoments

#print axioms FittedMoments.word_estimate
#print axioms FittedMoments.raw_estimate
#print axioms FittedMoments.ren_estimate
