import FittedMoments.Sampling
import FittedMoments.Powers

/-! Smearing costs exactly the physical fourth power of the side in the site sum. The remaining coefficient factor grows at most polynomially for each fixed word and period. -/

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

def amount (R : Renormalization tr) (i N d : ℕ) (x : Mark) : ℝ :=
  (tr.side i)^4 * (height d x.2 * fieldCap R i x.1 d (fun _ => 1) N)

theorem amount_growth (R : Renormalization tr) (i : ℕ) (x : Mark)
    (h : x.1 ∈ Label.dim d) :
    Grows tr (fun N => amount R i N d x) :=
  (growth_const tr _).mul ((growth_const tr _).mul (unit_field R i h))

theorem smear (R : Renormalization tr) (i N : ℕ) (x : Mark) (g : x.1 ∈ Label.dim d) :
    Budget (regulator tr i N) d (amount R i N d x) (R.smear i N x.1 x.2) := by
  refine ⟨mul_nonneg (by positivity)
    (mul_nonneg (height_nn d x.2) (fieldCap_pos R i x.1 d _ N)),
    good_smear R i N _ _,smear_cost R i N g x.2,?_⟩
  intro U
  rw [Renormalization.smear]
  exact (weighted_sum _ _ _).trans (bound_site_sum tr i N _ (grid R g U x.2))

theorem list_growth (R : Renormalization tr) (i : ℕ) (w : Word)
    (e : ∀ p ∈ w, p.1 ∈ Label.dim d) :
    Grows tr (fun N => (w.map (amount R i N d)).prod) := by
  induction w with
  | nil => exact growth_const tr 1
  | cons x w ih =>
    rw [List.forall_mem_cons] at e
    exact (amount_growth R i x e.1).mul (ih e.2)

end FittedMoments

#print axioms FittedMoments.amount_growth
#print axioms FittedMoments.smear
#print axioms FittedMoments.list_growth
