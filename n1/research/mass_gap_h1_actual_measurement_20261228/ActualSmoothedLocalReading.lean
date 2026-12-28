import XuGap.ActualSmoothedOperator
import XuGap.ActualSmoothContractionReading
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : JointSpectrum H)
theorem actualSmoothed_core_even_to_bounded (r : ℝ) (hr : 0 < r) (A : H →L[ℂ] H) (f : TimeTest)
    (g : Grading T.resolution.smooth)
    (h : Commute (actualSmoothedOperator T r A f hr) g.core) :
    Commute (T.average r A f) g.sign := by
  apply ContinuousLinearMap.ext
  intro x
  have hc : IsClosed {y : H | T.average r A f (g.sign y) = g.sign (T.average r A f y)} :=
    isClosed_eq ((T.average r A f).continuous.comp g.sign.continuous)
      (g.sign.continuous.comp (T.average r A f).continuous)
  apply closure_minimal _ hc (T.resolution.dense x)
  intro y hy
  exact congrArg Subtype.val (DFunLike.congr_fun h.eq ⟨y,hy⟩)

def actualSlopeCost (f : TimeTest) : ℝ := ∫ t, ‖SchwartzMap.pderivCLM ℂ (1:ℝ) f t‖

omit [CompleteSpace H] in
theorem actualDiffTest_opBound (r : ℝ) (hr : 0 < r)
    (A : H →L[ℂ] H) (hA : ‖A‖ ≤ 1) (f : TimeTest) :
    r*‖T.average r A (actualDiffTest r f)‖ ≤ actualSlopeCost f := by
  have he : r*(∫ t, ‖actualDiffTest r f t‖)=actualSlopeCost f := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    change r * ‖(Complex.I/(r:ℂ)) • SchwartzMap.pderivCLM ℂ (1:ℝ) f t‖=_
    rw [norm_smul,norm_div,Complex.norm_I,Complex.norm_real,Real.norm_of_nonneg hr.le,
      ← mul_assoc,mul_one_div_cancel hr.ne',one_mul]
  have hi := (T.average_bound r A (actualDiffTest r f)).trans
    (mul_le_of_le_one_right (by positivity) hA)
  exact (mul_le_mul_of_nonneg_left hi hr.le).trans_eq he

def actualSmoothedLocalReading (G : Superalgebra T.resolution.smooth) (g : Grading T.resolution.smooth)
    (hEnergy : G.P 0=actualEnergyGenerator T) (r : ℝ) (hr : 0 < r)
    (A : H →L[ℂ] H) (f : TimeTest)
    (hA : ‖A‖ ≤ 1) (hSym : ContinuousLinearMap.adjoint A=A)
    (hf : ∀ t, conj (f t)=f t) (hfNorm : (∫ t, ‖f t‖)=1)
    (hEven : Commute (actualSmoothedOperator T r A f hr) g.core) :
    LocalReading G g r (actualSlopeCost f) := by
  let B (k : ℕ) := T.average r A (actualDiffTests r f k)
  have hChain := actualAverage_chain T r A f hr
  let hkeep (k : ℕ) (v : T.resolution.smooth) :=
    actualWeakTimeChain_preserves T B hChain k v
  have hSym' : ∀ u v : H, ⟪B 0 u,v⟫_ℂ=⟪u,B 0 v⟫_ℂ := T.average_hermitian r A f hSym hf
  have hNorm : ‖B 0‖ ≤ 1 := by
    exact (T.average_bound r A f).trans (by rw [hfNorm,one_mul]; exact hA)
  refine LocalReading.ofSmoothContraction B hkeep hSym'
    (actualSmoothed_core_even_to_bounded T r hr A f g hEven)
    hNorm hr.le (actualDiffTest_opBound T r hr A hA f) ?_
  intro k v
  have he := actualWeakTimeAct_diff T B hChain k v
  have hh := congrArg Subtype.val he
  change ((B k v : H)+(actualEnergyGenerator T (actualWeakTimeAct T B hChain k v):H)) =
    B k ((v:H)+(actualEnergyGenerator T v:H))+B (k+1) v at hh
  rw [map_add] at hh
  rw [hEnergy]
  change (actualEnergyGenerator T (actualWeakTimeAct T B hChain k v):H) =
    B k (actualEnergyGenerator T v)+B (k+1) v
  exact add_left_cancel (hh.trans (by abel))

#print axioms XuGap.actualSmoothed_core_even_to_bounded
#print axioms XuGap.actualDiffTest_opBound
-- public definition proof audit
#print axioms XuGap.actualSmoothedLocalReading
end XuGap
