import FittedMoments.Raw

/-! No mass comparison enters the uncentered cost. The bound on each fixed fitted coefficient and the finite derivative and word sets suffice. -/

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

theorem unit_word (tr : Trajectory) (l : List Factor) :
    Grows tr (fun N => wordCap (tr.a N) 1 l) :=
  (growth_const tr _).mul ((spacing_power tr _).mul (growth_const tr _))

theorem unit_raw (R : Renormalization tr) (i : ℕ) (h : V ∈ Label.dim d)
    (γ : List (Fin 4)) :
    Grows tr (fun N => rawCap (tr.a N) 1 d (R.ren i N V γ)) :=
  growth_sum (allowed d)
    (fun l N => ‖coeff l (R.ren i N V γ)‖ * wordCap (tr.a N) 1 l) fun l _ =>
      (ren_growth R i h γ l).mul (unit_word tr l)

theorem unit_field (R : Renormalization tr) (i : ℕ) (h : V ∈ Label.dim d) :
    Grows tr (fieldCap R i V d (fun _ => 1)) :=
  growth_sum (derivatives d)
    (fun γ N => rawCap (tr.a N) 1 d (R.ren i N V γ)) fun γ _ => unit_raw R i h γ

end FittedMoments

#print axioms FittedMoments.unit_word
#print axioms FittedMoments.unit_raw
#print axioms FittedMoments.unit_field
