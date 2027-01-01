import FittedMoments.Answer
import FittedMoments.Smear

/-! The two Taylor coefficients are read at the same lattice and coupling as the physical fitted word. No coefficient of a centered observable occurs on the right. -/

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

variable {tr : Trajectory} {d j : ℕ}

def bill (R : Renormalization tr) (i d : ℕ) (w : Word) (j N : ℕ) : ℝ :=
  cost j * ((w.length:ℝ)+1) * (w.map (amount R i N d)).prod

def mixed (r : ActualU1FiniteRegulator) (j k : ℕ) :=
  factor r j ^ k * sizeAt r j

theorem mixed_nn (r : ActualU1FiniteRegulator) (j k : ℕ) : 0 ≤ mixed r j k :=
  mul_nonneg (pow_nonneg (factor_nn r j) _) (norm_nonneg _)

theorem bill_growth (R : Renormalization tr) (i j : ℕ) (w : Word)
    (h : ∀ p ∈ w, p.1 ∈ Label.dim d) : Grows tr (bill R i d w j) :=
  (growth_const tr _).mul (list_growth R i w h)

set_option maxHeartbeats 640000 in
theorem finite (R : Renormalization tr) (i N : ℕ) (w : Word)
    (h : ∀ p ∈ w, p.1 ∈ Label.dim d) (b : w.length * d ≤ 6*j)
    (u : Window (regulator tr i N) j) :
    ‖remainder R i N w‖ ≤ bill R i d w j N * mixed (regulator tr i N) j w.length := by
  have l : (w.map (fun _ => d)).sum = w.length * d := by
    clear h b
    induction w with
    | nil => simp
    | cons x w ih => rw [List.map_cons,List.sum_cons,List.length_cons,ih,Nat.succ_mul,add_comm]
  unfold OrderedIndex.remainder OrderedIndex.observed OrderedIndex.smearList bill mixed
  exact response_bound (w:=w) (r:=regulator tr i N) (F:=fun x : Mark => R.smear i N x.1 x.2)
    (C:=amount R i N d) (d:=fun _ => d) u
    (fun x a => smear R i N x (h x a)) (l.le.trans b)

end FittedMoments

#print axioms FittedMoments.mixed_nn
#print axioms FittedMoments.bill_growth
#print axioms FittedMoments.finite
