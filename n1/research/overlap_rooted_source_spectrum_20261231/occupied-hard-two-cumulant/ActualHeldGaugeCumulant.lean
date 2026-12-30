import ActualHardTwoMarks
import ActualHardTwoWeight
import NilpotentLog

/-! Exact scalar marked cumulants at held V on the actual hard-two law.
Gauge factors are all scalar even coefficients. The physical spin
grade/ordering is retained separately in the literal heldSpinWord.
Use the already proved positional finite log/exp, not a new cumulant axiom.
Conditional division is ONLY by W_eff on its positive support. -/
namespace Step17Source.Occupied.HardTwo
noncomputable section
open Matrix Complex MeasureTheory
open scoped BigOperators
open Step17Prep.Subset Step17Prep.Exponent Step17Prep.Log

variable (N : ℕ+)

/-- Scalar gauge-mark moment at held coarse V. On zero coarse fibers all
undivided moments vanish; set the unit source there for the finite log.
This never divides by the signed fermionic functional. -/
def heldGaugeMoment (β : ℝ) (c : Paper.SU2→ℝ) (V : Paper.GaugeField N) :
    Coeff (RawPhysicalMark N) :=
  if effectiveWeight N β c V = 0 then oneCoeff
  else fun w => fineGaugeCoefficient N β c (jointGaugeWord N w) V /
    (effectiveWeight N β c V:ℂ)

def scalarGrade : RawPhysicalMark N→Bool := fun _=>false

def heldGaugeConnected (β : ℝ) (c : Paper.SU2→ℝ) (V : Paper.GaugeField N) :
    Coeff (RawPhysicalMark N) :=
  actualLog (scalarGrade N) (heldGaugeMoment N β c V)

theorem scalarGrade_even (Z : Coeff (RawPhysicalMark N)) :
    EvenCoeff (scalarGrade N) Z := by
  intro w hw
  clear hw
  have he : oddCount (scalarGrade N) w=0 := by
    induction w with
    | nil=>rfl
    | cons m w ih=>rw [oddCount_cons,ih]; rfl
  rw [he]
  exact Even.zero

theorem heldGaugeMoment_unit (β : ℝ) (c : Paper.SU2→ℝ) (V : Paper.GaugeField N) :
    UnitEven (scalarGrade N) (heldGaugeMoment N β c V) := by
  refine ⟨?_,scalarGrade_even N _⟩
  unfold heldGaugeMoment
  split_ifs with h
  · simp [oneCoeff]
  · change fineGaugeCoefficient N β c (jointGaugeWord N []) V / (effectiveWeight N β c V:ℂ)=1
    rw [show jointGaugeWord N []=(fun _=>1) from rfl,fineGaugeCoefficient_one,
      div_self (ofReal_ne_zero.mpr h)]

theorem heldGaugeConnected_empty (β : ℝ) (c : Paper.SU2→ℝ) (V : Paper.GaugeField N) :
    heldGaugeConnected N β c V []=0 :=
  actualLog_zero _ _

/-- An actual nonzero effective weight is strictly positive. The
conditional quotient is therefore used only on its genuine support. -/
theorem effectiveWeight_positive_of_ne (β : ℝ) {c : Paper.SU2→ℝ} (hc : Paper.IsCutoff c)
    (V : Paper.GaugeField N) (h : effectiveWeight N β c V≠0) :
    0<effectiveWeight N β c V :=
  lt_of_le_of_ne (effectiveWeight_nonnegative N β hc V) (Ne.symm h)

/-- At a zero-weight fiber the chosen unit moment has the identically
zero connected source. No log of a zero physical partition is taken. -/
theorem heldGaugeConnected_zero_fiber (β : ℝ) (c : Paper.SU2→ℝ) (V : Paper.GaugeField N)
    (h : effectiveWeight N β c V=0) :
    heldGaugeConnected N β c V=0 := by
  have he : heldGaugeMoment N β c V=oneCoeff := by simp [heldGaugeMoment,h]
  funext w
  cases w with
  | nil => exact heldGaugeConnected_empty N β c V
  | cons m w =>
    change head m (actualLog (scalarGrade N) (heldGaugeMoment N β c V)) w=0
    rw [head_actualLog _ _ (heldGaugeMoment_unit N β c V)]
    have hm : head m (heldGaugeMoment N β c V)=0 := by
      rw [he]
      funext l
      simp [head,oneCoeff]
    rw [hm]
    simp [conv,correctedValue]

/-- On positive held-V support, and also the real zero fiber (where
all undivided coefficients vanish), the reconstructed joint source is
exactly the true unnormalized marked coefficient. No independence. -/
theorem actual_gauge_cumulant_reconstruct (β : ℝ) {c : Paper.SU2→ℝ} (hc : Paper.IsCutoff c)
    (V : Paper.GaugeField N) (w : List (RawPhysicalMark N)) :
    fineGaugeCoefficient N β c (jointGaugeWord N w) V =
      (effectiveWeight N β c V:ℂ) *
        actualExp (scalarGrade N) (heldGaugeConnected N β c V) w := by
  rw [heldGaugeConnected,exp_log _ _ (heldGaugeMoment_unit N β c V)]
  unfold heldGaugeMoment
  split_ifs with h
  · simp [h,zero_effectiveWeight_fiber_zero N β hc V h]
  · field_simp [ofReal_ne_zero.mpr h]

/-- Full joint raw marked word on this actual hard-two source. The
conditional scalar cumulant is reconstructed FIRST, multiplied once by
the true W_eff and the original ordered spin read on the same coarse V.
Neither spin order nor the signed physical vacuum is redefined. -/
theorem actual_connected_marked_numerator (β : ℝ) {c : Paper.SU2→ℝ} (hc : Paper.IsCutoff c)
    (w : List (RawPhysicalMark N)) :
    Paper.latticeIntegral β c (rawPhysicalWord N w) =
      ∫ V, ((effectiveWeight N β c V:ℂ) *
        actualExp (scalarGrade N) (heldGaugeConnected N β c V) w) *
          Paper.berezin (Paper.gaussian (coarseKernel N V)*heldSpinWord N w)
        ∂Paper.gaugeMeasure N := by
  rw [actual_joint_raw_marked_coefficient N β hc w]
  simp_rw [actual_gauge_cumulant_reconstruct N β hc]

theorem actual_connected_marked_expectation (β : ℝ) {c : Paper.SU2→ℝ} (hc : Paper.IsCutoff c)
    (w : List (RawPhysicalMark N)) :
    Paper.expectation β c (rawPhysicalWord N w) =
      (∫ V, ((effectiveWeight N β c V:ℂ) *
        actualExp (scalarGrade N) (heldGaugeConnected N β c V) w) *
          Paper.berezin (Paper.gaussian (coarseKernel N V)*heldSpinWord N w)
        ∂Paper.gaugeMeasure N) / hardTwoIntegral N β c (fun _=>1) := by
  unfold Paper.expectation
  rw [actual_connected_marked_numerator N β hc w,
    actual_hardTwo_integral N β hc _ (Paper.tame_const 1)]

/-- A singleton gauge factor is already the ordinary first cumulant. -/
theorem heldGaugeConnected_single (β : ℝ) (c : Paper.SU2→ℝ) (V : Paper.GaugeField N)
    (m : RawPhysicalMark N) :
    heldGaugeConnected N β c V [m] = heldGaugeMoment N β c V [m] := by
  unfold heldGaugeConnected actualLog
  rw [truncLog_apply]
  simp [power,conv_one_right,aug,oneCoeff]

/-- The joined coefficient for two actual physical markers is their
conditional covariance. This is NOT zero merely because their stencils
are disjoint. All subset moments refer to the same W_eff, same physical
fine Wilson weight and same held coarse V. -/
theorem heldGaugeConnected_pair (β : ℝ) (c : Paper.SU2→ℝ) (V : Paper.GaugeField N)
    (m n : RawPhysicalMark N) :
    heldGaugeConnected N β c V [m,n] =
      heldGaugeMoment N β c V [m,n] -
        heldGaugeMoment N β c V [m] * heldGaugeMoment N β c V [n] := by
  let Z := heldGaugeMoment N β c V
  have hz : Z []=1 := (heldGaugeMoment_unit N β c V).1
  unfold heldGaugeConnected actualLog
  rw [truncLog_apply]
  rw [show [m,n].length=2 by rfl]
  rw [Finset.sum_range_succ,Finset.sum_range_one]
  simp only [zero_add,pow_zero,pow_one,Nat.cast_one,inv_one,mul_one,
    power,conv_one_right,one_mul]
  have e : conv (scalarGrade N) (aug Z) (aug Z) [m,n]=
      (2:ℂ)*Z [m]*Z [n] := by
    unfold conv correctedValue
    simp [splits,removeHead,keepHead,scalarGrade,oddCount,aug,oneCoeff,hz]
    ring
  change aug Z [m,n] + _ * conv (scalarGrade N) (aug Z) (aug Z) [m,n] = _
  rw [e]
  simp [aug,oneCoeff]
  ring

/-- The corrected bilinear has gauge factor one. In a nonzero held
fiber, its higher connected coefficients with that occurrence first
are zero. This is an exact conditional fine-gauge fact, NOT absence
of connected physical fermion correlations. -/
theorem bilinear_head_connected_zero (β : ℝ) (c : Paper.SU2→ℝ) (V : Paper.GaugeField N)
    (hv : effectiveWeight N β c V≠0)
    (x : Paper.Lattice N) (u : Bool) (w : List (RawPhysicalMark N)) (hw : w≠[]) :
    heldGaugeConnected N β c V (.bilinear x u :: w)=0 := by
  let m := RawPhysicalMark.bilinear x u
  let Z := heldGaugeMoment N β c V
  have hZ : UnitEven (scalarGrade N) Z := heldGaugeMoment_unit N β c V
  have hm : head m Z = Z := by
    funext t
    change heldGaugeMoment N β c V (m::t) = heldGaugeMoment N β c V t
    unfold heldGaugeMoment
    rw [if_neg hv]
    have ht : jointGaugeWord N (m::t)=jointGaugeWord N t := by
      funext U
      change (1:ℂ)*jointGaugeWord N t U = _
      simp
    rw [ht]
  change head m (actualLog (scalarGrade N) Z) w=0
  rw [head_actualLog _ _ hZ,hm,conv_actualInv _ _ hZ.1]
  simp [oneCoeff,hw]

/-- The actual pair connected coefficient involving a gauge-independent
bilinear vanishes also when it is SECOND. No false assertion about the
full physical connected hierarchy. -/
theorem bilinear_second_gauge_pair_zero (β : ℝ) (c : Paper.SU2→ℝ) (V : Paper.GaugeField N)
    (hv : effectiveWeight N β c V≠0)
    (m : RawPhysicalMark N) (x : Paper.Lattice N) (u : Bool) :
    heldGaugeConnected N β c V [m,.bilinear x u]=0 := by
  rw [heldGaugeConnected_pair]
  have he1 : heldGaugeMoment N β c V [m,.bilinear x u]=heldGaugeMoment N β c V [m] := by
    unfold heldGaugeMoment
    rw [if_neg hv]
    have heq : jointGaugeWord N [m,.bilinear x u]=jointGaugeWord N [m] := by
      funext U
      simp [jointGaugeWord,markGaugeFactor]
    rw [heq]
  have he2 : heldGaugeMoment N β c V [.bilinear x u]=1 := by
    unfold heldGaugeMoment
    rw [if_neg hv]
    change fineGaugeCoefficient N β c (fun _=>1*1) V / (effectiveWeight N β c V:ℂ)=1
    simp only [mul_one]
    rw [fineGaugeCoefficient_one,div_self (ofReal_ne_zero.mpr hv)]
  rw [he1,he2,mul_one,sub_self]

end
end Step17Source.Occupied.HardTwo

#print axioms Step17Source.Occupied.HardTwo.scalarGrade_even
#print axioms Step17Source.Occupied.HardTwo.heldGaugeMoment_unit
#print axioms Step17Source.Occupied.HardTwo.heldGaugeConnected_empty
#print axioms Step17Source.Occupied.HardTwo.effectiveWeight_positive_of_ne
#print axioms Step17Source.Occupied.HardTwo.heldGaugeConnected_zero_fiber
#print axioms Step17Source.Occupied.HardTwo.actual_gauge_cumulant_reconstruct
#print axioms Step17Source.Occupied.HardTwo.actual_connected_marked_numerator
#print axioms Step17Source.Occupied.HardTwo.actual_connected_marked_expectation
#print axioms Step17Source.Occupied.HardTwo.heldGaugeConnected_single
#print axioms Step17Source.Occupied.HardTwo.heldGaugeConnected_pair
#print axioms Step17Source.Occupied.HardTwo.bilinear_head_connected_zero
#print axioms Step17Source.Occupied.HardTwo.bilinear_second_gauge_pair_zero
