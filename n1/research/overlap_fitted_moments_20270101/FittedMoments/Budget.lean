import FittedMoments.Turn

/-! A deterministic bound before ordering, together with the actual regulator, the admissible coefficients and a doubled dimension. The scalar used in a correction can be any complex number. -/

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

structure Budget (r : ActualU1FiniteRegulator) (d : ℕ) (B : ℝ)
    (A : Insertion r.geometry.n) : Prop where
  pos : 0 ≤ B
  good : A ∈ Compact.Good r.geometry.n
  mem : ∀ U, A U ∈ room r.geometry.n d
  bound : ∀ U, weighted 1 (A U) ≤ B

variable {r : ActualU1FiniteRegulator} {d e : ℕ} {B C : ℝ} {A F : Insertion r.geometry.n}

theorem Budget.enlarge (p : Budget r d B A) (m : d ≤ e) (u : B ≤ C) :
    Budget r e C A :=
  ⟨p.pos.trans u, p.good, fun U => OrderedIndex.raise m (p.mem U),
    fun U => (p.bound U).trans u⟩

theorem unit (r : ActualU1FiniteRegulator) (d : ℕ) : Budget r d 1 1 :=
  ⟨zero_le_one,good_one r,fun _ => room_one d,fun _ => (weighted_one _ 1).le⟩

theorem empty (r : ActualU1FiniteRegulator) (d : ℕ) : Budget r d 0 0 :=
  ⟨le_rfl,Submodule.zero_mem _,fun _ => Submodule.zero_mem _,fun _ => (weighted_zero _ 1).le⟩

theorem Budget.turn (p : Budget r d B A) : Budget r d B (rotated A) :=
  ⟨p.pos,good_rotated p.good,fun U => turn_room (p.mem U),
    fun U => (turn_weight _).trans (p.bound U)⟩

theorem Budget.mul (p : Budget r d B A) (q : Budget r e C F) :
    Budget r (d+e) (B*C) (A*F) :=
  ⟨mul_nonneg p.pos q.pos,good_mul p.good q.good,fun U => room_mul (p.mem U) (q.mem U),
    fun U => (weighted_mul _ _ _).trans (mul_le_mul (p.bound U) (q.bound U)
      (weighted_pos _ _) p.pos)⟩

end FittedMoments

#print axioms FittedMoments.Budget.enlarge
#print axioms FittedMoments.unit
#print axioms FittedMoments.empty
#print axioms FittedMoments.Budget.turn
#print axioms FittedMoments.Budget.mul
