import Su2Block.Detection
import Su2Joint.Borel
import Su2Iteration.Images

/-! Exact conditional integration with respect to the stationary reference. The result represents the same ket as the physical block and is contractive before normalization. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable {J : Type}

structure Relative (n : ℕ) where
  value : Config n → Bra (Slot n)
  bounded : Observable n (Slot n) value

def Relative.physical (D : Relative n) : Density n where
  read U := (reference n).comp (LinearMap.mulRight ℂ (D.value U))
  bounded p := ((Observable.const p).product D.bounded).read (fun _ => reference n)
    (fun _ => bounded_continuous continuous_const)

def Relative.cost (D : Relative n) :=
  uniform (spinSize (Slot n) (h:=2) (by norm_num)) D.value

def push (D : Relative (n*3)) : Relative n :=
  ⟨_,integrate_observable (conditional_observable D.bounded)⟩

theorem push_read (D : Relative (n*3)) (V : Config n) (p : Bra (Slot n)) :
    (push D).physical.read V p = (block D.physical).read V p := by
  let φ : Ket (Slot n) := (reference n).comp (LinearMap.mulLeft ℂ p)
  change φ (integrate (conditional_observable D.bounded) V) = _
  rw [integrate_apply,block_density]
  exact integral_congr_ae (Eventually.of_forall fun w =>
    (transfer (rebuild V w) p (D.value (rebuild V w))).symm)

theorem push_physical (D : Relative (n*3)) : (push D).physical = block D.physical := by
  apply separated
  intro V k f
  exact push_read _ _ _

theorem push_cost [NeZero n] (e : Even n) (D : Relative (n*3)) : (push D).cost ≤ D.cost := by
  apply (uniform_haar _ (conditional_observable D.bounded)).trans
  exact uniform_le _ fun U => (conditional_bound U e (D.value U)).trans (pointwise _ D.bounded U)

theorem tagged_cost [Fintype J] [NeZero n] (ρ : Weights J) (e : Even n)
    {P : Config (n*3) → Bra (Slot (n*3) ⊕ J)} (h : Observable (n*3) (Slot (n*3) ⊕ J) P) :
    uniform (rowSize (Slot n) ρ (h:=2) (by norm_num)) (integrate (tagged_observable h)) ≤
      uniform (rowSize (Slot (n*3)) ρ (h:=2) (by norm_num)) P :=
  (uniform_haar _ (tagged_observable h)).trans (uniform_le _ fun U =>
    (tagged_bound U ρ e (P U)).trans (pointwise _ h U))

variable (r : FixedRegulator)

def tower : (j : ℕ) → Relative (Block.period r j) → Relative r.geometry.n
  | 0, D => D
  | j+1, D => tower j (push (n:=Block.period r j) D)

theorem tower_cost (j : ℕ) (D : Relative (Block.period r j)) : (tower r j D).cost ≤ D.cost := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    exact (ih _).trans (push_cost (refined r j).geometry.even D)

theorem tower_physical (j : ℕ) (D : Relative (Block.period r j)) :
    (tower r j D).physical = iterateBlock r j D.physical := by
  induction j with
  | zero => rfl
  | succ j ih => rw [tower,ih,push_physical,iterateBlock]

theorem extensive (j : ℕ) (K : ℝ) :
    K * (Block.period r j:ℝ)^4 = ((81:ℝ)^j * K) * (r.geometry.n:ℝ)^4 := by
  rw [(refinement r j).1]
  push_cast
  rw [mul_pow,← pow_mul,mul_comm j, pow_mul]
  ring

end XuGap.Su2Construction.Joint
end
