import Su2Iteration.Accumulate
import Su2Iteration.Fibers
import Su2Block.Events

/-! The insertions can be odd, depend on the retained links and occur at every level. Their order is coarsest first, with each subsequent insertion on the right. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable (r : FixedRegulator)

structure Marks where
  test : ∀ i, Config (period r i) → Bra (Slot (period r i))
  bounded : ∀ i, Observable (period r i) (Slot (period r i)) (test i)

def unmarked : Marks r where
  test := fun _ _ => 1
  bounded := fun _ => .const _

variable {r} (A : Marks r)

def inserted : (j : ℕ) → Density (period r j) → Density r.geometry.n
  | 0, D => mark D (A.bounded 0)
  | j+1, D => inserted j (block (n:=period r j) (mark D (A.bounded (j+1))))

def transmit : (j : ℕ) → Config (period r j) → Bra r.slots → Bra (Slot (period r j))
  | 0, U, p => p * A.test 0 U
  | j+1, U, p => pull (mean (n:=period r j) U) (1/3)
      (transmit j (path (n:=period r j) U) p) * A.test (j+1) U

theorem transmit_observable (j : ℕ) {P : r.gaugeConfig → Bra r.slots}
    (h : Observable r.geometry.n r.slots P) :
    Observable (period r j) (Slot (period r j)) (fun U => transmit A j U (P (coarsen r j U))) := by
  induction j with
  | zero => exact h.product (A.bounded 0)
  | succ j ih =>
    exact (observable_pull _ (mean_continuous (period r j)) (1/3)
      (ih.precomp (path_continuous (period r j)).measurable)).product (A.bounded (j+1))

theorem transmit_unmarked (r : FixedRegulator) (j : ℕ) (U : Config (period r j)) (p : Bra r.slots) :
    transmit (unmarked r) j U p = chain r j U p := by
  induction j with
  | zero => exact mul_one p
  | succ j ih =>
    rw [transmit,ih,chain,LinearMap.comp_apply]
    exact mul_one _

theorem inserted_nested (j : ℕ) (D : Density (period r j)) (V : r.gaugeConfig) (p : Bra r.slots) :
    (inserted A j D).read V p = nested r j (fun U => D.read U (transmit A j U p)) V := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [inserted,ih,nested]
    unfold integrateFiber
    simp only [transmit,rebuild_path]
    rfl

theorem inserted_fiber (j : ℕ) (D : Density (period r j)) (V : r.gaugeConfig) (p : Bra r.slots) :
    (inserted A j D).read V p =
      ∫ w, let U := (history r j).assemble (w,V)
           D.read U (transmit A j U p) ∂(history r j).law := by
  rw [inserted_nested]
  exact (history r j).slice ((transmit_observable A j (.const p)).read D.read D.bounded) V

theorem inserted_integral (j : ℕ) (D : Density (period r j)) {P : r.gaugeConfig → Bra r.slots}
    (h : Observable r.geometry.n r.slots P) :
    (∫ V, (inserted A j D).read V (P V) ∂linkMeasure r.geometry.n) =
      ∫ U, D.read U (transmit A j U (P (coarsen r j U))) ∂linkMeasure (period r j) := by
  rw [← nested_integral (r:=r) (j:=j) ((transmit_observable A j h).read D.read D.bounded)]
  exact integral_congr_ae (Eventually.of_forall fun V =>
    (inserted_nested A j D V (P V)).trans
      (nested_factor r j (fun U p => D.read U (transmit A j U p)) P V).symm)

end XuGap.Su2Construction.Block
end
