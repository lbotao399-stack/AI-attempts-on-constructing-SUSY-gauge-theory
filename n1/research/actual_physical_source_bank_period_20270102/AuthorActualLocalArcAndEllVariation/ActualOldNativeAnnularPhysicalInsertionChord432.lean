import ActualOldNativeSinePathQuadraticCore432
import ActualOldCompactGivenMinSameRaw432
import ActualOldNativeSameDirectionInsertionAdd432
import ActualOldLocalGaugeStoredTransportCore432
import OriginalActualNativeQuaternionChord851
import OriginalActualRepairPathCompatibility851
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeQuaternionChord851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativeSignedPathStokes948
  XuGap.ActualRepairCompactAngle851 XuGap.ActualNativeGroupedPathPrice851
open scoped BigOperators Matrix
noncomputable section

/-- Actual compact SU2 physical exponential, all real color inputs.
Uniform chord estimate, with physical color sup norm, no finite-volume
factor or use of an arbitrary local selector. -/
theorem actualOldNativeFrameInsertionChord432(v:Fin 3→ℝ):
    chord (actualFrameExpGroup v)≤2*‖v‖:=by
  let a:=Real.sqrt (∑c:Fin 3,v c^2)
  have ha:0≤a:=Real.sqrt_nonneg _
  have ha2:a^2=∑c:Fin 3,v c^2:=Real.sq_sqrt (by positivity)
  have hsq:=chord_sq (actualFrameExpGroup v)
  rw [actualFrameExpGroupMatrix,actualFrameExpQuat,←ha2,actualFrameCosSquareEval] at hsq
  have hv:∀c:Fin 3,(v c)^2≤‖v‖^2:=by
    intro c
    have h:= (sq_le_sq₀ (abs_nonneg (v c)) (norm_nonneg v)).2
      (show |v c|≤‖v‖ from by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v c)
    simpa only [sq_abs] using h
  have hsum:∑c:Fin 3,v c^2≤3*‖v‖^2:=by
    calc
      _≤∑_:Fin 3,‖v‖^2:=Finset.sum_le_sum (fun c _=>hv c)
      _=3*‖v‖^2:=by simp
  have hcos:chord (actualFrameExpGroup v)^2=2-2*Real.cos a:=by
    simpa [quat,Complex.add_re,Complex.mul_re,←Complex.ofReal_cos] using hsq
  have hs:4*(Real.sin (a/2))^2≤a^2:=by
    have hh:=Real.abs_sin_le_abs (x:=a/2)
    have hb:|a/2|=a/2:=abs_of_nonneg (by positivity)
    rw [hb] at hh
    have h2:= (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 hh
    rw [sq_abs] at h2
    nlinarith
  have hdouble:=Real.cos_two_mul (a/2)
  rw [show 2*(a/2)=a by ring] at hdouble
  have hc:chord (actualFrameExpGroup v)^2≤4*‖v‖^2:=by
    nlinarith [hcos,hdouble,Real.sin_sq_add_cos_sq (a/2),hs,ha2,hsum,sq_nonneg ‖v‖]
  have hc0:0≤chord (actualFrameExpGroup v):=Real.sqrt_nonneg _
  exact (sq_le_sq₀ hc0 (by positivity:0≤2*‖v‖)).1 (by nlinarith only [hc])

variable {n:ℕ}[NeZero n]

/-- Along the same true physical insertion arc, a fixed local
frame does not change the size of the inserted color coordinate. -/
theorem actualOldNativeAnnularGaugeReadChord432
    (g:Site n→SU2)(U:Config n)(a:ActualFrameInput n)
    (s:ℝ)(hs:s∈Set.Icc (0:ℝ) 1)(e:Link n):
    chord (actualOldLocalGaugeField432 g (actualOldPhysicalInsertedField432 U (s•a)) e)≤
      chord (actualOldLocalGaugeField432 g U e)+2*‖a‖:=by
  let v:Fin 3→ℝ:=fun c=>a (e,c)
  have hv:‖v‖≤‖a‖:=by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg a)).mpr
    intro c
    exact norm_le_pi_norm a (e,c)
  have hsv:‖s•v‖≤‖a‖:=by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
    exact (mul_le_mul_of_nonneg_left hv hs.1).trans
      ((mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)).trans_eq (one_mul _))
  have he:actualOldLocalGaugeField432 g (actualOldPhysicalInsertedField432 U (s•a)) e=
      (g e.1*actualFrameExpGroup (s•v)*(g e.1)⁻¹)*
        actualOldLocalGaugeField432 g U e:=by
    unfold actualOldLocalGaugeField432 actualOldPhysicalInsertedField432
    change g e.1*(actualFrameExpGroup (s•v)*U e)*(g (advance e.1 e.2))⁻¹=_
    group
  rw [he]
  have h:=nativeChordMul (g e.1*actualFrameExpGroup (s•v)*(g e.1)⁻¹)
    (actualOldLocalGaugeField432 g U e)
  rw [chordConj] at h
  exact h.trans (by linarith [actualOldNativeFrameInsertionChord432 (s•v),
    mul_le_mul_of_nonneg_left hsv (by norm_num:0≤(2:ℝ))])

/-- Every actual positive/negative stored read in the original
path is now bounded on the full held interval, by the same fixed
base local gauge and literal source direction. No count over
the period. -/
theorem actualOldNativeAnnularGaugePathChord432
    (g:Site n→SU2)(U:Config n)(a:ActualFrameInput n)
    (s:ℝ)(hs:s∈Set.Icc (0:ℝ) 1)(x:Site n)(p:List Step)
    (δ:ℝ)(hδ:0≤δ)
    (hread:∀e∈actualRouteReads x p,chord (actualOldLocalGaugeField432 g U e)≤δ):
    chord (signedTransport (actualOldLocalGaugeField432 g
      (actualOldPhysicalInsertedField432 U (s•a))) x p)≤(p.length:ℝ)*(δ+2*‖a‖):=by
  apply actualOldLocalWeakRouteChord432 _ _ _ _ (by positivity)
  intro e he
  exact (actualOldNativeAnnularGaugeReadChord432 g U a s hs e).trans
    (add_le_add (hread e he) (show 2*‖a‖≤2*‖a‖ from le_rfl))

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFrameInsertionChord432

#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularGaugeReadChord432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularGaugePathChord432
