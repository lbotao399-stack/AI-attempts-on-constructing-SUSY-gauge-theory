import Regularity.WeakAction
import Regularity.Moment

/-!
# Every tested weak solution has a smooth scalar representative
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open Matrix
open scoped Matrix.L2OpNorm ComplexConjugate
open XuGap.NativePTransitions947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2 fundamental colorBasis)
open UnitAddTorus
open XuGap.NativePTransitions947 (Vec Shift)
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.NativeGridCells947 (unitMeasure unitCell unitMeasure_probability)
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure unitMeasure := unitMeasure_probability


open Finset

variable {ε : ℝ} {X v : Vec → Fiber}

theorem cancel_coeff (X v : Vec → Fiber) (k : Shift) (i j : Fin 4) :
    coeff (pairing X (fun x => G j (G i (v x)))) k +
    coeff (pairing X (fun x => G i (G j (v x)))) k =
    if i = j then 2*coeff (pairing X v) k else 0 := by
  by_cases m : i = j
  · subst j
    rw [if_pos rfl,two_mul]
    simp only [involution]
  · simp only [if_neg m,anticommutation i j m,coeff,pairing,inner_neg_right,
      mul_neg,integral_neg,add_neg_cancel]

theorem Weak.contract (h : Weak ε X) (p : Test v) (k : Shift) :
    square k * ‖coeff (pairing X v) k‖ ≤
    height k * ∑ i, ‖coeff (pairing X (D ε (fun x => G i (v x)))) k‖ :=
  contract_bound (b:=fun i j => coeff (pairing X (fun x => G j (G i (v x)))) k)
    (cancel_coeff X v k) (fun i => h.row (p.cliff i) k)

theorem Weak.moments (h : Weak ε X) (r : ℕ) :
    ∀ v, Test v → ∃ C : ℝ, 0 ≤ C ∧
      ∀ k, ‖coeff (pairing X v) k‖ * height k ^ r ≤ C := by
  induction r with
  | zero =>
    intro v p
    refine ⟨∫ x, ‖pairing X v x‖ ∂unitMeasure,
      integral_nonneg (fun x => norm_nonneg _),fun k => ?_⟩
    rw [pow_zero,mul_one]
    exact h.bound p k
  | succ r ih =>
    intro v p
    obtain ⟨A,A0,ha⟩ := ih v p
    choose B B0 hb using fun i => ih _ ((p.cliff i).dirac ε)
    refine ⟨2 * (A+∑ i, B i),mul_nonneg (by norm_num)
      (add_nonneg A0 (sum_nonneg fun i _ => B0 i)),fun k => ?_⟩
    refine (gain (norm_nonneg _) r (h.contract p k)).trans
      (mul_le_mul_of_nonneg_left (add_le_add (ha k) ?_) (by norm_num))
    rw [sum_mul]
    exact sum_le_sum fun i _ => hb i k

theorem Weak.rapid (h : Weak ε X) (p : Test v) : Rapid (coeff (pairing X v)) :=
  fun r => h.moments r v p

def reading (X v : Vec → Fiber) := synthesis (coeff (pairing X v))

theorem Weak.smooth_reading (h : Weak ε X) (p : Test v) :
    ContDiff ℝ ∞ (reading X v) := (h.rapid p).smooth

theorem Weak.represents (h : Weak ε X) (p : Test v) :
    reading X v =ᵐ[unitMeasure] pairing X v := identify (h.paired p) (h.rapid p)

#print axioms XuGap.MagneticGrid.Regularity.cancel_coeff
#print axioms XuGap.MagneticGrid.Regularity.Weak.contract
#print axioms XuGap.MagneticGrid.Regularity.Weak.moments
#print axioms XuGap.MagneticGrid.Regularity.Weak.rapid
#print axioms XuGap.MagneticGrid.Regularity.reading
#print axioms XuGap.MagneticGrid.Regularity.Weak.smooth_reading
#print axioms XuGap.MagneticGrid.Regularity.Weak.represents

end XuGap.MagneticGrid.Regularity
