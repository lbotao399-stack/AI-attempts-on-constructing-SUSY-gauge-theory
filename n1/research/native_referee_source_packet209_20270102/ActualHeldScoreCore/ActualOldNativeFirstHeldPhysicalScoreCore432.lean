import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.CStarAlgebra.Matrix
import XuGap.ActualU1AdjointAlgebraU01
namespace Step17Source.Occupied.HardTwo
noncomputable section
def actualFrameCosSeries (s:ℝ):ℝ:=
  ∑'j:ℕ,((-1:ℝ)^j*s^j)/(Nat.factorial (2*j):ℝ)
def actualFrameSincSeries (s:ℝ):ℝ:=
  ∑'j:ℕ,((-1:ℝ)^j*s^j)/(Nat.factorial (2*j+1):ℝ)
end
end Step17Source.Occupied.HardTwo
noncomputable section
namespace Step17Source.Occupied.HardTwo
open FormalMultilinearSeries NormedSpace
open scoped NNReal ENNReal

def actualFrameSquareCoeff432 (k n:ℕ):ℝ:=
  (-1:ℝ)^n/(Nat.factorial (2*n+k):ℝ)

theorem actualFrameSquareCoeffNorm432 (k n:ℕ):
    ‖actualFrameSquareCoeff432 k n‖≤(Nat.factorial n:ℝ)⁻¹:=by
  unfold actualFrameSquareCoeff432
  rw [norm_div,norm_pow,norm_neg,norm_one,one_pow,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  rw [one_div]
  have hn:(n.factorial:ℝ)≤((2*n+k).factorial:ℝ):=by
    exact_mod_cast Nat.factorial_le (by omega : n≤2*n+k)
  exact inv_anti₀ (by positivity) hn

theorem actualFrameSquareSeriesRadius432 (k:ℕ):
    (ofScalars ℝ (actualFrameSquareCoeff432 k)).radius=⊤:=by
  apply FormalMultilinearSeries.radius_eq_top_of_summable_norm
  intro r
  have hExp:Summable (fun n:ℕ=>‖NormedSpace.expSeries ℝ ℝ n‖*(r:ℝ)^n):=
    (NormedSpace.expSeries ℝ ℝ).summable_norm_mul_pow
      (by rw [NormedSpace.expSeries_radius_eq_top]; simp)
  apply Summable.of_nonneg_of_le (fun _=>by positivity) _ hExp
  intro n
  rw [NormedSpace.expSeries_eq_ofScalars,ofScalars_norm,ofScalars_norm]
  have h:=actualFrameSquareCoeffNorm432 k n
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa [Real.norm_eq_abs,abs_of_nonneg (show 0≤((n.factorial:ℝ)⁻¹) by positivity)] using h

theorem actualFrameSquareSeriesAnalytic432 (k:ℕ):
    AnalyticOnNhd ℝ (fun s:ℝ=>∑'n,actualFrameSquareCoeff432 k n*s^n) Set.univ:=by
  let p:=ofScalars ℝ (actualFrameSquareCoeff432 k)
  intro s hs
  have hm:s∈Metric.eball (0:ℝ) p.radius:=by
    rw [show p.radius=⊤ from actualFrameSquareSeriesRadius432 k]
    exact edist_lt_top _ _
  have hp:=p.analyticOnNhd s hm
  change AnalyticAt ℝ (ofScalarsSum (E:=ℝ) (actualFrameSquareCoeff432 k)) s at hp
  simpa only [ofScalarsSum_eq_tsum,smul_eq_mul] using hp

theorem actualFrameCosSeriesSmooth432 :
    ContDiff ℝ ⊤ actualFrameCosSeries:=by
  have h:AnalyticOnNhd ℝ actualFrameCosSeries Set.univ:=by
    convert actualFrameSquareSeriesAnalytic432 0 using 1
    funext s
    unfold actualFrameCosSeries actualFrameSquareCoeff432
    apply tsum_congr
    intro n
    rw [Nat.add_zero]
    -- coefficient*power versus literal numerator/power denominator
    ring
  exact h.contDiff

theorem actualFrameSincSeriesSmooth432 :
    ContDiff ℝ ⊤ actualFrameSincSeries:=by
  have h:AnalyticOnNhd ℝ actualFrameSincSeries Set.univ:=by
    convert actualFrameSquareSeriesAnalytic432 1 using 1
    funext s
    unfold actualFrameSincSeries actualFrameSquareCoeff432
    apply tsum_congr
    intro n
    ring
  exact h.contDiff

end Step17Source.Occupied.HardTwo

namespace Step17Source.Occupied.HardTwo
noncomputable section
theorem actualFrameCosSquareEval (r:ℝ):
    actualFrameCosSeries (r^2)=Real.cos r:=by
  rw [Real.cos_eq_tsum]
  unfold actualFrameCosSeries
  apply tsum_congr
  intro j
  rw [←pow_mul]

theorem actualFrameSincSquareEval (r:ℝ)(hr:r≠0):
    actualFrameSincSeries (r^2)=Real.sin r/r:=by
  rw [eq_div_iff hr]
  unfold actualFrameSincSeries
  rw [←tsum_mul_right,Real.sin_eq_tsum]
  apply tsum_congr
  intro j
  rw [←pow_mul]
  have hpow:r^(2*j+1)=r^(2*j)*r:=pow_succ r (2*j)
  rw [hpow]
  ring

theorem actualFrameSincZero:actualFrameSincSeries 0=1:=by
  unfold actualFrameSincSeries
  rw [tsum_eq_single 0]
  · norm_num
  · intro j hj
    simp [zero_pow hj]


end
end Step17Source.Occupied.HardTwo



noncomputable section
namespace Step17Source.Occupied.HardTwo

/-- The literal compact chart Haar factor, expressed as a smooth function
of squared radius. This includes the true value at radius zero. -/
def actualFirstHeldHaarSq432 (q : ℝ) : ℝ := actualFrameSincSeries q ^ 2

theorem actualFirstHeldHaarSqFloor432 (q : ℝ)
    (hq : q ∈ Set.Icc 0 ((Real.pi / 2)^2)) :
    (2 / Real.pi)^2 ≤ actualFirstHeldHaarSq432 q := by
  have hp := Real.pi_pos
  have hq0 := hq.1
  let r := Real.sqrt q
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrs : r^2 = q := Real.sq_sqrt hq0
  have hr : r ≤ Real.pi / 2 := by
    by_contra! h
    have hm := mul_pos (sub_pos.mpr h) (add_pos_of_nonneg_of_pos hr0
      (by positivity : 0 < Real.pi / 2))
    nlinarith [hq.2]
  rw [← hrs]
  unfold actualFirstHeldHaarSq432
  by_cases hz : r = 0
  · rw [hz, zero_pow (by decide : (2:ℕ) ≠ 0), actualFrameSincZero]
    have hle : 2 / Real.pi ≤ 1 := (div_le_one hp).2 Real.two_le_pi
    have hnon : 0 ≤ 2 / Real.pi := by positivity
    nlinarith
  · rw [actualFrameSincSquareEval r hz]
    have hrp : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hz)
    have hle : 2 / Real.pi ≤ Real.sin r / r :=
      (le_div_iff₀ hrp).2 (Real.mul_le_sin hr0 hr)
    have hnon : 0 ≤ 2 / Real.pi := by positivity
    exact pow_le_pow_left₀ hnon hle 2

theorem actualFirstHeldHaarSqSmooth432 :
    ContDiff ℝ ⊤ actualFirstHeldHaarSq432 := by
  exact actualFrameSincSeriesSmooth432.pow 2

/-- Choose one scalar derivative bound on the same fixed compact Haar
interval, before any field, component, or lattice period. -/
theorem actualFirstHeldHaarSqDerivBound432 :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ q ∈ Set.Icc 0 ((Real.pi / 2)^2),
      |deriv actualFirstHeldHaarSq432 q| ≤ K := by
  have hc : Continuous (fun q => |deriv actualFirstHeldHaarSq432 q|) :=
    (actualFirstHeldHaarSqSmooth432.continuous_deriv (by simp)).abs
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image
      (f := fun q : ℝ => |deriv actualFirstHeldHaarSq432 q|)
      (K := Set.Icc 0 ((Real.pi / 2)^2)) hc.continuousOn
  refine ⟨max 0 B,le_max_left _ _,?_⟩
  intro q hq
  exact le_trans (hB ⟨q,hq,rfl⟩) (le_max_right _ _)

/-- Actual squared radius coordinate derivative, with literal 3 physical
colors. No division by radius and no chart derivative at a false branch. -/
theorem actualFirstHeldHaarSqLogDerivative432
    (v : ℝ → Fin 3 → ℝ) (s : ℝ) (dv : Fin 3 → ℝ)
    (h : ∀ c, HasDerivAt (fun t => v t c) (dv c) s)
    (hq : (∑ c, (v s c)^2) ∈ Set.Icc 0 ((Real.pi / 2)^2)) :
    HasDerivAt
      (fun t => Real.log (actualFirstHeldHaarSq432 (∑ c, (v t c)^2)))
      (deriv actualFirstHeldHaarSq432 (∑ c, (v s c)^2) *
        (∑ c, 2 * v s c * dv c) /
        actualFirstHeldHaarSq432 (∑ c, (v s c)^2)) s := by
  have hd : HasDerivAt (fun t => ∑ c, (v t c)^2)
      (∑ c, 2 * v s c * dv c) s := by
    apply HasDerivAt.fun_sum
    intro c hc
    convert (h c).pow 2 using 1 <;> first | exact rfl | norm_num [Pi.pow_apply] <;> ring
  have hJ : HasDerivAt actualFirstHeldHaarSq432
      (deriv actualFirstHeldHaarSq432 (∑ c, (v s c)^2))
      (∑ c, (v s c)^2) :=
    (actualFirstHeldHaarSqSmooth432.differentiable (by simp)).differentiableAt.hasDerivAt
  have hpos : 0 < actualFirstHeldHaarSq432 (∑ c, (v s c)^2) :=
    lt_of_lt_of_le (by positivity : 0 < (2 / Real.pi)^2)
      (actualFirstHeldHaarSqFloor432 _ hq)
  have hc : HasDerivAt (fun t => actualFirstHeldHaarSq432 (∑ c, (v t c)^2))
      (deriv actualFirstHeldHaarSq432 (∑ c, (v s c)^2) *
        (∑ c, 2 * v s c * dv c)) s := by
    simpa only [Function.comp_def] using hJ.comp s hd
  exact hc.log hpos.ne'

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstHeldHaarSqFloor432
#print axioms Step17Source.Occupied.HardTwo.actualFirstHeldHaarSqSmooth432
#print axioms Step17Source.Occupied.HardTwo.actualFirstHeldHaarSqDerivBound432
#print axioms Step17Source.Occupied.HardTwo.actualFirstHeldHaarSqLogDerivative432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators

theorem actualFirstHeldHaarColorRadius432 (v : Fin 3 → ℝ)
    (hq : (∑ c, (v c)^2) ∈ Set.Icc 0 ((Real.pi/2)^2)) (c : Fin 3) :
    |v c| ≤ Real.pi/2 := by
  have hs : (v c)^2 ≤ ∑ d, (v d)^2 :=
    Finset.single_le_sum (fun d _ => sq_nonneg (v d)) (Finset.mem_univ c)
  by_contra! h
  have hm := mul_pos (sub_pos.mpr h)
    (add_pos_of_nonneg_of_pos (abs_nonneg (v c)) (by positivity : 0 < Real.pi / 2))
  have ha : |v c| ^ 2 = (v c)^2 := sq_abs _
  nlinarith [hq.2,ha]

theorem actualFirstHeldHaarColorPrice432 (v dv : Fin 3 → ℝ)
    (hq : (∑ c, (v c)^2) ∈ Set.Icc 0 ((Real.pi/2)^2))
    (P : ℝ) (hP : 0 ≤ P) (hV : ∀ c, |dv c| ≤ P) :
    |∑ c, 2 * v c * dv c| ≤ 6*(Real.pi/2)*P := by
  calc
    _ ≤ ∑ c, |2 * v c * dv c| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _c : Fin 3, 2*(Real.pi/2)*P := by
      apply Finset.sum_le_sum
      intro c hc
      rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      gcongr
      · exact actualFirstHeldHaarColorRadius432 v hq c
      · exact hV c
    _ = _ := by simp; ring

/-- One exact physical held link; its three color slots price one chart
Haar derivative. The positive denominator is the true compact sinc². -/
theorem actualFirstHeldHaarLogPrice432 (K P : ℝ)
    (hK : 0 ≤ K) (hP : 0 ≤ P)
    (hBound : ∀ q ∈ Set.Icc 0 ((Real.pi/2)^2),
      |deriv actualFirstHeldHaarSq432 q| ≤ K)
    (v dv : Fin 3 → ℝ)
    (hq : (∑ c, (v c)^2) ∈ Set.Icc 0 ((Real.pi/2)^2))
    (hV : ∀ c, |dv c| ≤ P) :
    |deriv actualFirstHeldHaarSq432 (∑ c, (v c)^2) *
        (∑ c, 2 * v c * dv c) /
        actualFirstHeldHaarSq432 (∑ c, (v c)^2)|
      ≤ K*(6*(Real.pi/2)*P)/((2/Real.pi)^2) := by
  have hfloor := actualFirstHeldHaarSqFloor432 _ hq
  have hpos : 0 < (2 / Real.pi)^2 := by positivity
  have hJ : 0 < actualFirstHeldHaarSq432 (∑ c, (v c)^2) :=
    lt_of_lt_of_le hpos hfloor
  rw [abs_div,abs_mul,abs_of_nonneg hJ.le]
  apply le_trans (div_le_div_of_nonneg_right
    (mul_le_mul (hBound _ hq) (actualFirstHeldHaarColorPrice432 v dv hq P hP hV)
      (abs_nonneg _) hK) hJ.le)
  exact div_le_div_of_nonneg_left (by positivity) hpos hfloor

/-- Sum over actual held physical links, *not* Used scalar coordinates.
The previously established actual component partition defines this H. -/
theorem actualFirstHeldHaarRosterLogPrice432 {E : Type*} [DecidableEq E]
    (H : Finset E) (v dv : E → Fin 3 → ℝ)
    (K P : ℝ) (hK : 0 ≤ K) (hP : 0 ≤ P)
    (hBound : ∀ q ∈ Set.Icc 0 ((Real.pi/2)^2),
      |deriv actualFirstHeldHaarSq432 q| ≤ K)
    (hq : ∀ e ∈ H, (∑ c, (v e c)^2) ∈ Set.Icc 0 ((Real.pi/2)^2))
    (hV : ∀ e ∈ H, ∀ c, |dv e c| ≤ P) :
    |∑ e ∈ H, deriv actualFirstHeldHaarSq432 (∑ c, (v e c)^2) *
        (∑ c, 2*v e c*dv e c) /
        actualFirstHeldHaarSq432 (∑ c, (v e c)^2)|
      ≤ H.card * (K*(6*(Real.pi/2)*P)/((2/Real.pi)^2)) := by
  calc
    _ ≤ ∑ e ∈ H, |deriv actualFirstHeldHaarSq432 (∑ c, (v e c)^2) *
        (∑ c, 2*v e c*dv e c) /
        actualFirstHeldHaarSq432 (∑ c, (v e c)^2)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _e ∈ H, K*(6*(Real.pi/2)*P)/((2/Real.pi)^2) :=
      Finset.sum_le_sum (fun e he =>
        actualFirstHeldHaarLogPrice432 K P hK hP hBound (v e) (dv e)
          (hq e he) (hV e he))
    _ = _ := by simp [nsmul_eq_mul]
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstHeldHaarColorRadius432
#print axioms Step17Source.Occupied.HardTwo.actualFirstHeldHaarColorPrice432
#print axioms Step17Source.Occupied.HardTwo.actualFirstHeldHaarLogPrice432
#print axioms Step17Source.Occupied.HardTwo.actualFirstHeldHaarRosterLogPrice432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualU1GaugeAdmissionU01
open scoped BigOperators

def actualOldSkewColorVector432 (u:SU2):Fin 3→ℝ:=
  fun c=>colorCoeff (fundamental u) c

def actualOldSkewRadius432 (u:SU2):ℝ:=
  Real.sqrt (∑c:Fin 3,(actualOldSkewColorVector432 u c)^2)

def actualOldSmallLog432 (u:SU2):Fin 3→ℝ:=
  let r:=actualOldSkewRadius432 u
  let f:=if r=0 then 1 else Real.arcsin r/r
  fun c=>f*actualOldSkewColorVector432 u c

end Step17Source.Occupied.Marked
end




noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01
open Filter
open scoped Topology

/-- Exact nonzero skew-coordinate radial quotient on the original
hemisphere chart has a fixed price, without a reciprocal radius loss. -/
theorem actualFirstHeldArcsinRatioPrice432 (r : ℝ) (hr : 0 < r)
    (h1 : r ≤ 1/2) :
    0 ≤ Real.arcsin r / r ∧ Real.arcsin r / r ≤ Real.pi/2 := by
  have ha0 : 0 ≤ Real.arcsin r := by
    simpa using Real.arcsin_le_arcsin hr.le
  have hs := Real.mul_le_sin ha0 (Real.arcsin_le_pi_div_two r)
  rw [Real.sin_arcsin (by linarith : -1 ≤ r) (by linarith : r ≤ 1)] at hs
  refine ⟨div_nonneg ha0 hr.le, (div_le_iff₀ hr).2 ?_⟩
  have hm := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ Real.pi/2)
  have he : Real.pi / 2 * (2 / Real.pi * Real.arcsin r) =
      Real.arcsin r := by field_simp
  rw [he] at hm
  simpa [mul_comm] using hm

/-- Literal actual physical skew radius, on a genuinely compact
subchart r ≤ 1/2 and away from its removable zero. -/
theorem actualFirstHeldNonzeroSkewRadiusDeriv432
    (u : ℝ → SU2) (s : ℝ) (dv : Fin 3 → ℝ)
    (h : ∀ c, HasDerivAt (fun t => actualOldSkewColorVector432 (u t) c) (dv c) s)
    (hr : 0 < actualOldSkewRadius432 (u s)) :
    HasDerivAt (fun t => actualOldSkewRadius432 (u t))
      ((∑ c, actualOldSkewColorVector432 (u s) c * dv c) /
        actualOldSkewRadius432 (u s)) s := by
  let v := fun t c => actualOldSkewColorVector432 (u t) c
  have hd : HasDerivAt (fun t => ∑ c, (v t c)^2)
      (∑ c, 2 * v s c * dv c) s := by
    apply HasDerivAt.fun_sum
    intro c hc
    convert (h c).pow 2 using 1 <;> first | exact rfl | simp [v,Pi.pow_apply,pow_one] <;> ring
  have hp : 0 ≤ ∑ c, (v s c)^2 := Finset.sum_nonneg (fun c _ => sq_nonneg _)
  have hne : (∑ c, (v s c)^2) ≠ 0 := by
    intro hz
    change 0 < Real.sqrt (∑ c, (v s c)^2) at hr
    rw [hz,Real.sqrt_zero] at hr
    exact lt_irrefl _ hr
  have hh := hd.sqrt hne
  convert hh using 1
  · rfl
  · change (∑ c, v s c * dv c) / _ = _
    have hs : (∑ c, 2 * v s c * dv c) = 2 * ∑ c, v s c * dv c := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c hc
      ring
    rw [hs]
    change (∑ c, v s c * dv c) / actualOldSkewRadius432 (u s) = _ / (2 * actualOldSkewRadius432 (u s))
    field_simp [hr.ne']

/-- Actual original small log derivative without any fitted log coordinate.
Here dr is the proved radius derivative of the same exact skew read. -/
theorem actualFirstHeldNonzeroSmallLogDeriv432
    (u : ℝ → SU2) (s : ℝ) (c : Fin 3) (dv dr : ℝ)
    (h : HasDerivAt (fun t => actualOldSkewColorVector432 (u t) c) dv s)
    (hR : HasDerivAt (fun t => actualOldSkewRadius432 (u t)) dr s)
    (hr : 0 < actualOldSkewRadius432 (u s))
    (h1 : actualOldSkewRadius432 (u s) ≤ 1/2) :
    let r := actualOldSkewRadius432 (u s)
    HasDerivAt (fun t => actualOldSmallLog432 (u t) c)
      ((Real.arcsin r/r)*dv +
        ((1/Real.sqrt (1-r^2) - Real.arcsin r/r) *
          (actualOldSkewColorVector432 (u s) c/r))*dr) s := by
  let r := actualOldSkewRadius432 (u s)
  have hn : r ≠ -1 := by linarith
  have hp : r ≠ 1 := by linarith
  have ha := (Real.hasDerivAt_arcsin hn hp).comp s hR
  have hf := ha.div hR hr.ne'
  have hg := hf.mul h
  have he : ∀ᶠ t in 𝓝 s, actualOldSkewRadius432 (u t) ≠ 0 :=
    hR.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hr.ne')
  have hEq : (fun t => (Real.arcsin (actualOldSkewRadius432 (u t)) /
      actualOldSkewRadius432 (u t))*actualOldSkewColorVector432 (u t) c)
      =ᶠ[𝓝 s] (fun t => actualOldSmallLog432 (u t) c) := by
    filter_upwards [he] with t ht
    simp [actualOldSmallLog432,ht]
  apply HasDerivAt.congr_of_eventuallyEq _ hEq.symm
  convert hg using 1 <;> try rfl
  simp only [Function.comp_def]
  try dsimp [r]
  have hs : Real.sqrt (1-r^2) ≠ 0 := by
    apply ne_of_gt
    apply Real.sqrt_pos.2
    nlinarith [hr, h1]
  try field_simp [hr.ne',hs]
  <;> ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstHeldArcsinRatioPrice432
#print axioms Step17Source.Occupied.Marked.actualFirstHeldNonzeroSkewRadiusDeriv432
#print axioms Step17Source.Occupied.Marked.actualFirstHeldNonzeroSmallLogDeriv432
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01
open Filter
open scoped Topology

/-- Remove the actual arcsin skew-radius quotient at zero by its
ordinary derivative; no derivative of an if branch is taken. -/
theorem actualFirstHeldArcsinRatioContinuousZero432 :
    ContinuousAt (fun r : ℝ => if r=0 then 1 else Real.arcsin r/r) 0 := by
  have hd : HasDerivAt Real.arcsin 1 0 := by
    simpa using (Real.hasDerivAt_arcsin (by norm_num : (0:ℝ) ≠ -1)
      (by norm_num : (0:ℝ) ≠ 1))
  convert hd.continuousAt_div using 1
  funext r
  by_cases h:r=0 <;> simp [h, Function.update]

/-- At zero skew radius, the actual small log has exactly the same
coordinate derivative as the literal skew color read. The radial
square-root need not be differentiable at zero. -/
theorem actualFirstHeldZeroSmallLogDeriv432
    (u : ℝ → SU2) (s : ℝ) (dv : Fin 3 → ℝ)
    (h : ∀ c, HasDerivAt (fun t => actualOldSkewColorVector432 (u t) c) (dv c) s)
    (hz : actualOldSkewRadius432 (u s)=0) (c : Fin 3) :
    HasDerivAt (fun t => actualOldSmallLog432 (u t) c) (dv c) s := by
  let X := fun t d => actualOldSkewColorVector432 (u t) d
  let r := fun t => actualOldSkewRadius432 (u t)
  let a := fun t => if r t=0 then 1 else Real.arcsin (r t)/r t
  have hrc : ContinuousAt r s := by
    have hq : ContinuousAt (fun t=>∑ d:Fin 3,(X t d)^2) s := by
      rw [show (fun t=>∑ d:Fin 3,(X t d)^2) = (fun t=>(X t 0)^2+(X t 1)^2+(X t 2)^2) by
        funext t; rw [Fin.sum_univ_three]]
      exact (((h 0).continuousAt.pow 2).add ((h 1).continuousAt.pow 2)).add ((h 2).continuousAt.pow 2)
    exact Real.continuous_sqrt.continuousAt.comp hq
  have hac : ContinuousAt a s := by
    have he : ContinuousAt (fun r : ℝ => if r=0 then 1 else Real.arcsin r/r) (r s) := by
      simpa [r,hz] using actualFirstHeldArcsinRatioContinuousZero432
    exact he.comp hrc
  have ha : a s=1 := by simp [a,r,hz]
  have hsum : ∑ d, (X s d)^2=0 := by
    have hs : (Real.sqrt (∑ d:Fin 3,(X s d)^2))^2 = ∑ d:Fin 3,(X s d)^2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun d _ => sq_nonneg (X s d))
    change (r s)^2 = _ at hs
    rw [show r s=0 from hz] at hs
    simpa using hs.symm
  have hx : X s c=0 := by
    have hs : (X s c)^2 ≤ ∑ d, (X s d)^2 :=
      Finset.single_le_sum (fun d _ => sq_nonneg (X s d)) (Finset.mem_univ c)
    rw [hsum] at hs
    nlinarith
  have hv := (h c).tendsto_slope
  have hac' : Tendsto a (𝓝[≠] s) (𝓝 1) := by
    rw [← ha]
    exact hac.tendsto.mono_left nhdsWithin_le_nhds
  have ht := hac'.mul hv
  apply hasDerivAt_iff_tendsto_slope.mpr
  rw [one_mul] at ht
  apply ht.congr'
  filter_upwards with t
  change a t * slope (fun x => X x c) s t =
    slope (fun t => a t * X t c) s t
  rw [slope_fun_def_field,slope_fun_def_field,hx,mul_zero]
  simp only [sub_zero]
  ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstHeldArcsinRatioContinuousZero432
#print axioms Step17Source.Occupied.Marked.actualFirstHeldZeroSmallLogDeriv432
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01

theorem actualFirstHeldSkewCoordinateBound432 (u : SU2) (c : Fin 3) :
    |actualOldSkewColorVector432 u c| ≤ actualOldSkewRadius432 u := by
  have hs : (actualOldSkewColorVector432 u c)^2 ≤
      ∑ d, (actualOldSkewColorVector432 u d)^2 :=
    Finset.single_le_sum (fun d _ => sq_nonneg _) (Finset.mem_univ c)
  have hr : 0 ≤ actualOldSkewRadius432 u := Real.sqrt_nonneg _
  have hsq : (actualOldSkewRadius432 u)^2 =
      ∑ d, (actualOldSkewColorVector432 u d)^2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun d _ => sq_nonneg _)
  by_contra! h
  have hm := mul_pos (sub_pos.mpr h)
    (add_pos_of_pos_of_nonneg (lt_of_le_of_lt hr h) hr)
  nlinarith [sq_abs (actualOldSkewColorVector432 u c)]

/-- Actual original skew-radius derivative on its nonzero branch costs
only three physical colors. -/
theorem actualFirstHeldSkewRadiusPrice432 (u : SU2) (dv : Fin 3 → ℝ)
    (P : ℝ) (hP : 0 ≤ P)
    (hV : ∀ c, |dv c| ≤ P) (hr : 0 < actualOldSkewRadius432 u) :
    |(∑ c, actualOldSkewColorVector432 u c * dv c) /
        actualOldSkewRadius432 u| ≤ 3*P := by
  rw [abs_div,abs_of_nonneg hr.le]
  apply (div_le_iff₀ hr).2
  calc
    _ ≤ ∑ c, |actualOldSkewColorVector432 u c * dv c| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _c : Fin 3, actualOldSkewRadius432 u * P := by
      apply Finset.sum_le_sum
      intro c hc
      rw [abs_mul]
      exact mul_le_mul (actualFirstHeldSkewCoordinateBound432 u c)
        (hV c) (abs_nonneg _) hr.le
    _ = _ := by simp; ring

theorem actualFirstHeldNonzeroLogPrice432
    (u : SU2) (c : Fin 3) (dv dr P : ℝ)
    (hP : 0 ≤ P) (hd : |dv| ≤ P) (hD : |dr| ≤ 3*P)
    (hr : 0 < actualOldSkewRadius432 u)
    (hsmall : actualOldSkewRadius432 u ≤ 1/2) :
    let r := actualOldSkewRadius432 u
    |(Real.arcsin r/r)*dv +
        ((1/Real.sqrt (1-r^2)-Real.arcsin r/r) *
          (actualOldSkewColorVector432 u c/r))*dr|
      ≤ (6+2*Real.pi)*P := by
  let r := actualOldSkewRadius432 u
  have hR : 0 < r := hr
  have h1 : r ≤ 1/2 := hsmall
  have hf := actualFirstHeldArcsinRatioPrice432 r hR h1
  have hS : (1/2:ℝ) ≤ Real.sqrt (1-r^2) := by
    have hpos : 0 ≤ 1-r^2 := by nlinarith
    have hs := Real.sq_sqrt hpos
    by_contra! h
    have hh := mul_pos (sub_pos.mpr h)
      (add_pos_of_pos_of_nonneg (by norm_num : (0:ℝ)<1/2) (Real.sqrt_nonneg (1-r^2)))
    nlinarith
  have hSp : 0 < Real.sqrt (1-r^2) := by linarith
  have hi : 1/Real.sqrt (1-r^2) ≤ 2 := by
    apply (div_le_iff₀ hSp).2
    linarith
  have hratio : |actualOldSkewColorVector432 u c/r| ≤ 1 := by
    rw [abs_div,abs_of_nonneg hR.le]
    exact (div_le_one hR).2 (actualFirstHeldSkewCoordinateBound432 u c)
  have hdiff : |1/Real.sqrt (1-r^2)-Real.arcsin r/r| ≤ 2+Real.pi/2 := by
    apply le_trans (abs_sub _ _)
    rw [abs_of_nonneg (by positivity : 0 ≤ 1/Real.sqrt (1-r^2)), abs_of_nonneg hf.1]
    linarith [hf.2]
  change |(Real.arcsin r/r)*dv +
      ((1/Real.sqrt (1-r^2)-Real.arcsin r/r) *
        (actualOldSkewColorVector432 u c/r))*dr| ≤ _
  calc
    _ ≤ |(Real.arcsin r/r)*dv| +
      |((1/Real.sqrt (1-r^2)-Real.arcsin r/r) *
        (actualOldSkewColorVector432 u c/r))*dr| := abs_add_le _ _
    _ ≤ (Real.pi/2)*P + (2+Real.pi/2)*1*(3*P) := by
      rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hf.1]
      apply add_le_add
      · exact mul_le_mul hf.2 hd (abs_nonneg _) (by positivity)
      · exact mul_le_mul (mul_le_mul hdiff hratio (abs_nonneg _)
          (by positivity)) hD (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- Genuine actual small log velocity bound at each physical held link,
including the removable branch, for one fixed compact skew chart. -/
theorem actualFirstHeldSmallLogVelocityPrice432
    (u : ℝ → SU2) (s : ℝ) (dv : Fin 3 → ℝ) (P : ℝ)
    (hP : 0 ≤ P) (hV : ∀ c, |dv c| ≤ P)
    (h : ∀ c, HasDerivAt (fun t => actualOldSkewColorVector432 (u t) c) (dv c) s)
    (hsmall : actualOldSkewRadius432 (u s) ≤ 1/2)
    (c : Fin 3) :
    ∃ d : ℝ, HasDerivAt (fun t => actualOldSmallLog432 (u t) c) d s ∧
      |d| ≤ (6+2*Real.pi)*P := by
  by_cases hz : actualOldSkewRadius432 (u s)=0
  · refine ⟨dv c,actualFirstHeldZeroSmallLogDeriv432 u s dv h hz c,?_⟩
    exact (hV c).trans (by nlinarith [Real.pi_pos])
  · have hr : 0 < actualOldSkewRadius432 (u s) :=
      lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hz)
    let dR := (∑ j, actualOldSkewColorVector432 (u s) j*dv j) /
      actualOldSkewRadius432 (u s)
    have hdR := actualFirstHeldNonzeroSkewRadiusDeriv432 u s dv h hr
    have hPdr := actualFirstHeldSkewRadiusPrice432 (u s) dv P hP hV hr
    exact ⟨_,
      actualFirstHeldNonzeroSmallLogDeriv432 u s c (dv c) dR (h c) hdR hr hsmall,
      actualFirstHeldNonzeroLogPrice432 (u s) c (dv c) dR P hP (hV c) hPdr hr hsmall⟩

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstHeldSkewCoordinateBound432
#print axioms Step17Source.Occupied.Marked.actualFirstHeldSkewRadiusPrice432
#print axioms Step17Source.Occupied.Marked.actualFirstHeldNonzeroLogPrice432
#print axioms Step17Source.Occupied.Marked.actualFirstHeldSmallLogVelocityPrice432
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix

/-- Exact actual skew coefficient is the displayed fundamental quaternion
entry on SU2, not an independently chosen velocity. -/
theorem actualFirstHeldSkewRead432 (u : SU2) :
    actualOldSkewColorVector432 u =
      ![(fundamental u 0 1).im,(fundamental u 0 1).re,(fundamental u 0 0).im] := by
  have hF := fundamental_form u
  rcases colorCoeff_formula (fundamental u) with ⟨h0,h1,h2⟩
  unfold actualOldSkewColorVector432
  funext c
  fin_cases c
  · change colorCoeff (fundamental u) 0 = (fundamental u 0 1).im
    rw [h0]
    have he := congrArg (fun A : Mat2 => A 1 0) hF
    simp [he,Complex.neg_im,Complex.conj_im]
  · change colorCoeff (fundamental u) 1 = (fundamental u 0 1).re
    rw [h1]
    have he := congrArg (fun A : Mat2 => A 1 0) hF
    simp [he,Complex.neg_re,Complex.conj_re]
  · change colorCoeff (fundamental u) 2 = (fundamental u 0 0).im
    rw [h2]
    have he := congrArg (fun A : Mat2 => A 1 1) hF
    simp [he,Complex.conj_im]

/-- The literal held relative group uses one fixed raw U and the inverse
of the actual moving copied link V. Its entry derivatives therefore
contain exactly two terms of the same moving physical velocity. -/
theorem actualFirstHeldMovingRelativeEntryDeriv432
    (U : SU2) (V : ℝ → SU2) (s : ℝ) (D : Mat2)
    (h : ∀ i j, HasDerivAt (fun t => fundamental (V t) i j) (D i j) s)
    (i j : Fin 2) :
    HasDerivAt (fun t => fundamental (U*(V t)⁻¹) i j)
      (∑ k, fundamental U i k * star (D j k)) s := by
  simp only [fund_mul,fund_inv,Matrix.mul_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply]
  apply HasDerivAt.fun_sum
  intro k hk
  have hd := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt s (h j k)
  exact hd.const_mul (fundamental U i k)

theorem actualFirstHeldMovingRelativeEntryPrice432 (U : SU2)
    (D : Mat2) (P : ℝ) (hP : 0 ≤ P) (hD : ∀ i j, ‖D i j‖ ≤ P)
    (i j : Fin 2) :
    ‖∑ k, fundamental U i k * star (D j k)‖ ≤ 2*P := by
  calc
    _ ≤ ∑ k, ‖fundamental U i k * star (D j k)‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin 2, P := by
      apply Finset.sum_le_sum
      intro k hk
      rw [norm_mul,norm_star]
      have he : ‖fundamental U i k‖ ≤ 1 :=
        entry_norm_bound_of_unitary U.val.property i k
      simpa using mul_le_mul he (hD j k) (norm_nonneg _) (by norm_num : (0:ℝ)≤1)
    _ = _ := by simp <;> ring

/-- Actual physical held skew derivatives and the exact compact-log
velocity price from the one copied field derivative, fixed raw U. -/
theorem actualFirstHeldMovingRelativeLogPrice432
    (U : SU2) (V : ℝ → SU2) (s : ℝ) (D : Mat2)
    (P : ℝ) (hP : 0 ≤ P) (hD : ∀ i j, ‖D i j‖ ≤ P)
    (h : ∀ i j, HasDerivAt (fun t => fundamental (V t) i j) (D i j) s)
    (hr : actualOldSkewRadius432 (U*(V s)⁻¹) ≤ 1/2) (c : Fin 3) :
    ∃ d : ℝ, HasDerivAt (fun t => actualOldSmallLog432 (U*(V t)⁻¹) c) d s ∧
      |d| ≤ (6+2*Real.pi)*(2*P) := by
  let E : Mat2 := fun i j => ∑ k, fundamental U i k * star (D j k)
  let dv : Fin 3 → ℝ := ![(E 0 1).im,(E 0 1).re,(E 0 0).im]
  have hE (i j : Fin 2) := actualFirstHeldMovingRelativeEntryDeriv432 U V s D h i j
  have hEP (i j : Fin 2) := actualFirstHeldMovingRelativeEntryPrice432 U D P hP hD i j
  have hd : ∀ j, HasDerivAt
      (fun t => actualOldSkewColorVector432 (U*(V t)⁻¹) j) (dv j) s := by
    intro j
    simp only [actualFirstHeldSkewRead432]
    fin_cases j
    · exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hE 0 1)
    · exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hE 0 1)
    · exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hE 0 0)
  have hp : ∀ j, |dv j| ≤ 2*P := by
    intro j
    fin_cases j
    · exact (Complex.abs_im_le_norm _).trans (hEP 0 1)
    · exact (Complex.abs_re_le_norm _).trans (hEP 0 1)
    · exact (Complex.abs_im_le_norm _).trans (hEP 0 0)
  exact actualFirstHeldSmallLogVelocityPrice432 (fun t => U*(V t)⁻¹)
    s dv (2*P) (by positivity) hp hd hr c
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstHeldSkewRead432
#print axioms Step17Source.Occupied.Marked.actualFirstHeldMovingRelativeEntryDeriv432
#print axioms Step17Source.Occupied.Marked.actualFirstHeldMovingRelativeEntryPrice432
#print axioms Step17Source.Occupied.Marked.actualFirstHeldMovingRelativeLogPrice432
