import XuGap.JointSpectrum
import XuGap.ContinuumDomain

/-!
# Integer energy slices and the Hamiltonian compressed at any real energy

Use the first interval up to and including one, then (j,j+1].
This puts the vacuum and every atom at a positive integer in one slice.
The first moment formula is exactly the spectral input to G5.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def sliceSymbol (j : ℕ) (p : FourMomentum) : ℂ :=
  if (j = 0 ∨ (j:ℝ) < p.1) ∧ p.1 ≤ (j:ℝ)+1 then 1 else 0

theorem slice_unit (j : ℕ) (p : FourMomentum) : ‖sliceSymbol j p‖ ≤ 1 := by
  unfold sliceSymbol
  split <;> simp

theorem slice_zero : sliceSymbol 0 = energySymbol 1 := by
  funext p
  simp [sliceSymbol,energySymbol]

theorem slice_bounded (j : ℕ) : BoundedSymbol (sliceSymbol j) := by
  refine ⟨?_,1,slice_unit j⟩
  by_cases hz : j = 0
  · rw [hz,slice_zero]
    exact (energySymbol_bounded 1).1
  · unfold sliceSymbol
    simp only [hz,false_or]
    exact Measurable.ite ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const)) measurable_const measurable_const

theorem slice_disjoint {j k : ℕ} (h : j < k) (p : FourMomentum) :
    sliceSymbol j p * sliceSymbol k p = 0 := by
  have he : (j:ℝ)+1 ≤ k := by exact_mod_cast (show j+1 ≤ k from h)
  have hk : k ≠ 0 := (Nat.zero_le j).trans_lt h |>.ne'
  by_cases hp : p.1 ≤ (j:ℝ)+1
  · simp [sliceSymbol,hk,not_lt_of_ge (hp.trans he)]
  · simp [sliceSymbol,hp]

variable (S : JointSpectrum H)

theorem JointSpectrum.slice_mul (j k : ℕ) :
    S.read (sliceSymbol j) * S.read (sliceSymbol k) =
    if j = k then S.read (sliceSymbol k) else 0 := by
  rw [← S.mul (slice_bounded _) (slice_bounded _)]
  split
  next he =>
    subst k
    congr 1
    funext p
    unfold sliceSymbol
    split <;> simp
  next he =>
    have h : (fun p => sliceSymbol j p * sliceSymbol k p) = fun _ => 0 := by
      funext p
      rcases lt_or_gt_of_ne he with h | h
      · exact slice_disjoint h p
      · rw [mul_comm, slice_disjoint h]
    rw [h,S.zero]

theorem JointSpectrum.slice_sum (n : ℕ) (hn : 0 < n) :
    ∑ j ∈ Finset.range n, S.read (sliceSymbol j) = S.cut n := by
  cases n with
  | zero => exact False.elim (lt_irrefl _ hn)
  | succ n =>
    induction n with
    | zero =>
      simp only [Nat.zero_add,Finset.sum_range_one,Nat.cast_one]
      rw [slice_zero]
      rfl
    | succ n ih =>
      let k := n+1
      have hs : sliceSymbol k = fun p =>
          energySymbol ((k:ℝ)+1) p - energySymbol k p := by
        have hk : k ≠ 0 := Nat.succ_ne_zero n
        funext p
        by_cases hp : p.1 ≤ k
        · have h : p.1 ≤ (k:ℝ) + 1 := by linarith
          simp [energySymbol,sliceSymbol,hp,h,hk,not_lt_of_ge hp]
        · simp [energySymbol,sliceSymbol,hp,hk,lt_of_not_ge hp]
      rw [Finset.sum_range_succ, ih (Nat.succ_pos _)]
      change S.cut k + S.read (sliceSymbol k) = S.cut (↑(k+1 : ℕ))
      rw [hs,S.sub (energySymbol_bounded _) (energySymbol_bounded _),show (↑(k+1:ℕ):ℝ) = (k:ℝ)+1 by simp]
      unfold JointSpectrum.cut
      abel

def JointSpectrum.resolution : UnitResolution H where
  band j := S.read (sliceSymbol j)
  contract j := S.cost (slice_bounded j) 1 (slice_unit j)
  diagonal j k v := by
    have h := congrArg (fun A : H →L[ℂ] H => A v) (S.slice_mul j k)
    by_cases he : j = k <;> simpa [he] using h
  exhaustive v := by
    refine (S.cut_tendsto v).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [← S.slice_sum n hn,ContinuousLinearMap.sum_apply]

theorem JointSpectrum.intervals (n : ℕ) (hn : 0 < n) :
    S.cut n = S.resolution.slice n := (S.slice_sum n hn).symm

def firstMoment (e : ℝ) (p : FourMomentum) :=
  if p.1 ≤ e then max p.1 0 else 0

theorem firstMoment_nonneg (e : ℝ) (p : FourMomentum) : 0 ≤ firstMoment e p := by
  unfold firstMoment
  split <;> simp

theorem firstMoment_le (e : ℝ) (p : FourMomentum) : firstMoment e p ≤ max e 0 := by
  unfold firstMoment
  split
  · exact max_le_max ‹_› le_rfl
  · exact le_max_right _ _

theorem firstMoment_measurable (e : ℝ) : Measurable (firstMoment e) :=
  Measurable.ite (measurableSet_le measurable_fst measurable_const)
    (measurable_fst.max measurable_const) measurable_const

def JointSpectrum.HP (e : ℝ) := S.read (fun p => (firstMoment e p : ℂ))

theorem JointSpectrum.spectral (e : ℝ) (x : H) :
    (∫⁻ p in {p : FourMomentum | p.1 ≤ e}, ENNReal.ofReal p.1 ∂S.μ x) =
        ENNReal.ofReal (⟪x,S.HP e x⟫_ℂ).re := by
  letI := S.finite x
  have hf : BoundedSymbol (fun p => (firstMoment e p : ℂ)) := by
    refine ⟨Complex.continuous_ofReal.measurable.comp (firstMoment_measurable e),max e 0,?_⟩
    intro p
    rw [Complex.norm_real,Real.norm_of_nonneg (firstMoment_nonneg _ _)]
    exact firstMoment_le _ _
  have hfi : Integrable (firstMoment e) (S.μ x) := by
    refine (integrable_const (max e 0)).mono' (firstMoment_measurable e).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (firstMoment_nonneg _ _)]
    exact firstMoment_le _ _
  rw [JointSpectrum.HP, S.measure hf,integral_complex_ofReal,Complex.ofReal_re,
    ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall (firstMoment_nonneg e)),
    ← lintegral_indicator (measurableSet_le measurable_fst measurable_const)]
  apply lintegral_congr
  intro p
  simp only [indicator,mem_setOf_eq,firstMoment]
  split
  next hp =>
    by_cases ha : 0 ≤ p.1
    · rw [max_eq_left ha]
    · rw [max_eq_right (le_of_not_ge ha), ENNReal.ofReal_zero,
        ENNReal.ofReal_of_nonpos (le_of_not_ge ha)]
  · simp

#print axioms XuGap.slice_unit
#print axioms XuGap.slice_zero
#print axioms XuGap.slice_bounded
#print axioms XuGap.slice_disjoint
#print axioms XuGap.JointSpectrum.slice_mul
#print axioms XuGap.JointSpectrum.slice_sum
#print axioms XuGap.JointSpectrum.intervals
#print axioms XuGap.firstMoment_nonneg
#print axioms XuGap.firstMoment_le
#print axioms XuGap.firstMoment_measurable
#print axioms XuGap.JointSpectrum.spectral

end XuGap
