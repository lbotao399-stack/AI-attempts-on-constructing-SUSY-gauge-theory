import NullTwist.Turning
import OrderedIndex.Contact

/-! The internal Wick operator factors through the exterior quotient on the full free algebra. The position signs are inherited from the original contact recursion. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open LatticeGap LatticeDag LatticeDag.Ordered LatticeDag.Compact LatticeDag.BoundsSplit
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeCharacter MeasureTheory
open LatticeDag.FieldNodes LatticeDag.Xi PairedWords
open LatticeGap.Xi
open OrderedIndex
open LatticeDag.OneMap LatticeDag.Symmetry
namespace NullTwist

variable {n : ℕ} [NeZero n]

theorem order_all (P : Obs n) :
    exterior n (order P) = XuGap.OriginalMeasure.Occupied.sourceAction
      (XuGap.OriginalMeasure.Occupied.contact n) (exterior n P) := by
  induction Exchange.mem_mon P using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨l,rfl⟩ := hp
    rw [PairedWords.order_mon,order_exterior,exterior_mon]
  | zero => simp only [map_zero]
  | add P Q _ _ h g => rw [map_add,map_add,map_add,h,g,map_add]
  | smul c P _ h => rw [map_smul,map_smul,map_smul,h,map_smul]

theorem order_congr {P Q : Obs n} (e : exterior n P = exterior n Q) :
    exterior n (order P) = exterior n (order Q) := by
  rw [order_all,order_all,e]

theorem mean_congr (r : ActualU1FiniteRegulator) {A B : Insertion r.geometry.n}
    (eq : ∀ U, exterior _ (A U) = exterior _ (B U)) :
    OrderedIndex.average r A = OrderedIndex.average r B := by
  unfold OrderedIndex.average expect
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun U => by
    dsimp only
    rw [OrderedIndex.read, OrderedIndex.read U (order (B U)), order_congr (eq U)]

theorem centered_congr (r : ActualU1FiniteRegulator) {A B : Insertion r.geometry.n}
    (eq : ∀ U, exterior _ (A U) = exterior _ (B U)) (U : r.gaugeConfig) :
    exterior _ (OrderedIndex.center r A U) = exterior _ (OrderedIndex.center r B U) := by
  simp only [OrderedIndex.center, mean_congr r eq, Pi.sub_apply, map_sub, eq U]

end NullTwist

#print axioms NullTwist.order_all
#print axioms NullTwist.order_congr
#print axioms NullTwist.mean_congr
#print axioms NullTwist.centered_congr
