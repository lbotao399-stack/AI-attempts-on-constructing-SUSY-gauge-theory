import FittedMoments.Products

/-! Each correction removes one factor from the measured list. Its missing centering allowance pays for taking the mean of the prefix and the rotated suffix together. -/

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

variable {r : ActualU1FiniteRegulator} {j : ℕ} {ι : Type}
    {F : ι → Insertion r.geometry.n} {d : ι → ℕ} {C : ι → ℝ} {w : List ι}

theorem correct (u : Window r j) (p : ∀ x ∈ w, Budget r (d x) (C x) (F x))
    {H : Insertion r.geometry.n} {e : ℕ} {B : ℝ} (h : Budget r e B H)
    (b : e + (w.map d).sum ≤ 6*j) :
    Budget r (e + (w.map d).sum) (w.length * B * price r j C w)
      (correction r H (w.map F)) := by
  induction w generalizing e B H with
  | nil =>
    simp only [List.map_nil,List.sum_nil,List.length_nil,Nat.cast_zero,zero_mul,correction]
    exact empty r _
  | cons x l ih =>
    rw [List.forall_mem_cons] at p
    rw [List.map_cons,List.sum_cons] at b
    rw [List.map_cons,List.sum_cons,List.map_cons,correction]
    have q := h.mul (turned u p.2 (by omega))
    have mn := (q.mean u (by omega)).trans
      (mul_le_mul_of_nonneg_left (rate_le r j) q.pos)
    have a := (p.1.scalar mn).enlarge (e:=e + (d x + (l.map d).sum)) (by omega) le_rfl
    have next := ih p.2 (h.mul (p.1.centered u (by omega)).turn) (by omega)
    rw [Nat.add_assoc e (d x)] at next
    have out := a.add next
    refine out.enlarge le_rfl ?_
    rw [List.length_cons,Nat.cast_succ,show price r j C (x::l) =
      factor r j * C x * price r j C l from rfl]
    exact le_of_eq (by ring)

end FittedMoments

#print axioms FittedMoments.correct
