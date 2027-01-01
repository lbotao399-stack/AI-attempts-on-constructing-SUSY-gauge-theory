import VisibleFlow.Supply

/-! Actual retained physical sample receiver. No identity of full response arrays
is required. The cutoff d is common for EVERY incoming n <= d, including n<d;
it may never be replaced by n. The physical source must supply each of the
four charge parts and the actual zero sample receipts from the same law. -/

noncomputable section
open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label Trajectory Renormalization)
open LatticeCharacter LevelFlow
open LatticeDag.OneMap OrderedIndex

namespace ActualOldVisiblePhysical432

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
variable {X : Type} [AddCommGroup X] [Module ℂ X]
variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]

/-- The four literal homogeneous pieces of one physical input. This is not a
change of the response map F and does not insert any new fitted parameter. -/
structure ChargeParts (G : Module.End ℂ Y) (v : Y) where
  piece : Fin 4 → Y
  eigenvalue : Fin 4 → ℂ
  total : (∑ k, piece k) = v
  eigen : ∀ k, G (piece k) = eigenvalue k • piece k

theorem pass_of_parts (T : Tests X V) (G : Module.End ℂ Y)
    (F : Y →ₗ[ℂ] Responses X) (d : ℕ) (v : Y)
    (P : ChargeParts G v)
    (hZero : ∀ k a α l, retain true d (T.orders a) α l →
      P.eigenvalue k ≠ phase l → T.sample a (F (P.piece k) α) l = 0) :
    VisibleFlow.Pass T G F d v := by
  have hP : ∀ k, VisibleFlow.Pass T G F d (P.piece k) :=
    fun k => (VisibleFlow.pass_zero T G F (d := d) (P.eigen k)).mpr (hZero k)
  let A := (readings T.read true d).comp (T.act.comp F)
  let B := (readings T.read true d).comp (F.comp G)
  have hAB : ∀ k, A (P.piece k) = B (P.piece k) := hP
  change A v = B v
  rw [← P.total, map_sum, map_sum]
  exact Finset.sum_congr rfl (fun k _ => hAB k)

variable {d : ℕ}

/-- This source receipt is indexed by the actual native finite basis of each
incoming field n. It checks the complete retained d menu, not an n-menu. -/
structure ActualIncoming (S : Layer Field d) where
  spin : S.tests.spin = quarter
  parts : ∀ n (p : 0 < n) (h : n ≤ d) k,
    ChargeParts (quarter n) (Module.finBasis ℂ (Field n) k)
  zero : ∀ n (p : 0 < n) (h : n ≤ d) k j a α l,
    retain true d (S.tests.orders a) α l →
    (parts n p h k).eigenvalue j ≠ phase l →
    S.tests.sample a (S.incoming n ((parts n p h k).piece j) α) l = 0

theorem actualIncoming_layerTest (S : Layer Field d) (R : ActualIncoming S) :
    VisibleFlow.layerTest S := by
  refine ⟨R.spin, ?_⟩
  intro n p h k
  exact (VisibleFlow.bare_pass S.tests (quarter n) (S.incoming n) (d := d)
    (Module.finBasis ℂ (Field n) k)).mp
      (pass_of_parts _ _ _ _ _ (R.parts n p h k) (R.zero n p h k))

/-- The transfer here is the literal origin, including the actual covered
ColumnTwist averaged Wick field. A separate source must identify this origin
with the one physical marked initial operator, not an arbitrary raw word. -/
structure ActualOrigin (A : Start d) where
  incoming : ActualIncoming A.level
  lift : WeightTurn.Lift A.lift
  parts : ∀ k, ChargeParts (rawQuarter : Module.End ℂ Raw)
    (VisibleFlow.origin A (roster d k))
  zero : ∀ k j a α l, retain true d (A.level.tests.orders a) α l →
    (parts k).eigenvalue j ≠ phase l →
    A.level.tests.sample a (A.transfer d ((parts k).piece j) α) l = 0

theorem actualOrigin_startTest (A : Start d) (R : ActualOrigin A) :
    VisibleFlow.startTest A := by
  refine ⟨actualIncoming_layerTest _ R.incoming, R.lift, ?_⟩
  intro k
  exact (VisibleFlow.bare_pass A.level.tests (rawQuarter : Module.End ℂ Raw)
    (A.transfer d) (d := d) (VisibleFlow.origin A (roster d k))).mp
      (pass_of_parts _ _ _ _ _ (R.parts k) (R.zero k))

theorem actualChart_chartTest (C : Chart d) (A : ActualOrigin C.initial)
    (route : ∀ S ∈ C.route, Nonempty (ActualIncoming S))
    (stamp : WeightTurn.Lift C.stamp) : VisibleFlow.chartTest C :=
  ⟨actualOrigin_startTest _ A, fun S h =>
    let ⟨R⟩ := route S h
    actualIncoming_layerTest S R, stamp⟩

end ActualOldVisiblePhysical432
