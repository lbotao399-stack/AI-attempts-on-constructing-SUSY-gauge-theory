import FittedMoments.Mean

/-! Products of centered inputs. The rotated list is centered only after the rotation. -/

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
namespace FittedMoments

def price {ι : Type} (r : ActualU1FiniteRegulator) (j : ℕ) (C : ι → ℝ) (w : List ι) : ℝ :=
  (w.map fun x => factor r j * C x).prod

variable {r : ActualU1FiniteRegulator} {j : ℕ} {ι : Type}
    {F : ι → Insertion r.geometry.n} {d : ι → ℕ} {C : ι → ℝ} {w : List ι}

theorem price_nonneg (j : ℕ) (p : ∀ x ∈ w, Budget r (d x) (C x) (F x)) :
    0 ≤ price r j C w := by
  induction w with
  | nil => exact zero_le_one
  | cons x l ih =>
    rw [List.forall_mem_cons] at p
    exact mul_nonneg (mul_nonneg (factor_nn _ _) p.1.pos) (ih p.2)

theorem prod (u : Window r j) (p : ∀ x ∈ w, Budget r (d x) (C x) (F x))
    (b : (w.map d).sum ≤ 6*j) :
    Budget r (w.map d).sum (price r j C w) (OrderedIndex.product r (w.map F)) := by
  induction w with
  | nil => exact unit r 0
  | cons x l ih =>
    rw [List.forall_mem_cons] at p
    rw [List.map_cons,List.sum_cons] at b
    exact (p.1.centered u (by omega)).mul (ih p.2 (by omega))

theorem turned (u : Window r j) (p : ∀ x ∈ w, Budget r (d x) (C x) (F x))
    (b : (w.map d).sum ≤ 6*j) :
    Budget r (w.map d).sum (price r j C w) (after r (w.map F)) := by
  rw [after,List.map_map]
  exact prod u (fun x h => (p x h).turn) b

theorem split_price (C : ι → ℝ) (w : List ι) :
    price r j C w = factor r j ^ w.length * (w.map C).prod := by
  induction w with
  | nil => simp [price]
  | cons x l ih =>
    change factor r j * C x * price r j C l = _
    rw [ih,List.length_cons,List.map_cons,List.prod_cons,pow_succ]
    ring

end FittedMoments

#print axioms FittedMoments.price_nonneg
#print axioms FittedMoments.prod
#print axioms FittedMoments.turned
#print axioms FittedMoments.split_price
