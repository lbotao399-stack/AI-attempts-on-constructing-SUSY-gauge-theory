import OriginalActualPhysicalRowsBuild851
import Mathlib.Tactic.Ring

/-! Original (10.9)-(10.14) direct/noise/retained/omitted/coarse
pointwise physical row prices with the literal compact native chord.
These retain exactly the same transported rows, not a replacement
unclipped action. Pre-L carry-smallness and actual selector/hit geometry
remain the explicitly displayed original quantitative inputs. -/
namespace XuGap.ActualPhysicalRowPointwisePrice851
open ActualNativeCurvatureChord851 ActualPhysicalRowsBuild851 ActualSixPhysicalRows851
  ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix
noncomputable section

def directEnergy (base c:ℝ)(U:SU2)(v:Fin 3→ℝ):ℝ :=
  base-(∑ i,v i*(c*curvature U i))+(∑ i,(v i)^2)/2

theorem directQuadraticGap (c:ℝ)(U:SU2)(v:Fin 3→ℝ):
    directEnergy (c^2*chord U^2/2) c U v =
      (∑ i,(c*curvature U i-v i)^2)/2+c^2*chord U^4/8:=by
  have h1:(∑ i:Fin 3,(c*curvature U i)^2)=c^2*(∑ i,(curvature U i)^2):=by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _=>by ring)
  have h2:(∑ i:Fin 3,(c*curvature U i-v i)^2)=
      (∑ i,(c*curvature U i)^2)-2*(∑ i,v i*(c*curvature U i))+(∑ i,(v i)^2):=by
    rw [Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _=>by ring)
  rw [h1,curvature_chord_exact] at h2
  unfold directEnergy
  rw [h2]
  ring

theorem directQuadraticNonneg (c:ℝ)(U:SU2)(v:Fin 3→ℝ):
    0≤directEnergy (c^2*chord U^2/2) c U v:=by
  rw [directQuadraticGap]
  positivity

theorem physicalCrossCap (c Vcap:ℝ)(hc:0≤c)(hv:0≤Vcap)(U:SU2)(v:Fin 3→ℝ)
    (h:∀ i,|v i|≤Vcap): (∑ i,v i*(c*curvature U i))≤3*Vcap*c*chord U:=by
  calc
    _ ≤ ∑ i:Fin 3,Vcap*c*chord U:=by
      apply Finset.sum_le_sum
      intro i _
      calc
        _ ≤ |v i*(c*curvature U i)| :=le_abs_self _
        _ = |v i| *(c* |curvature U i|):=by rw [abs_mul,abs_mul,abs_of_nonneg hc]
        _ ≤ Vcap*(c*chord U):=
          mul_le_mul (h i) (mul_le_mul_of_nonneg_left (curvatureAbs U i) hc)
            (mul_nonneg hc (abs_nonneg _)) hv
        _ = _ :=by ring
    _ = _ :=by simp; ring

/-- Weak positive direct fine or quadratic noise row; original retained
true threshold δt (W0t for noise), with preselected small physical pull. -/
theorem physicalQuadraticStrong (c Vcap δ t:ℝ)(hc:0≤c)(hv:0≤Vcap)
    (U:SU2)(v:Fin 3→ℝ)(h:∀ i,|v i|≤Vcap)
    (hseed:δ*t≤chord U)(hsmall:12*Vcap≤c*δ*t):
    c^2*chord U^2/4≤directEnergy (c^2*chord U^2/2) c U v:=by
  have hr:0≤chord U:=Real.sqrt_nonneg _
  have hc1:12*Vcap≤c*chord U:=hsmall.trans (by
    have hh:=mul_le_mul_of_nonneg_left hseed hc
    linarith only [hh])
  have hc2:=mul_le_mul_of_nonneg_right hc1 (mul_nonneg hc hr)
  have hcross:=physicalCrossCap c Vcap hc hv U v h
  have hsum:0≤∑ i,(v i)^2:=Finset.sum_nonneg (fun i _=>sq_nonneg _)
  unfold directEnergy
  nlinarith only [hc2,hcross,hsum]

/-- Genuine strong clipped fine row pays a positive linear tr reserve,
not an uncut quadratic tail. -/
theorem physicalLinearStrong (c Vcap b t:ℝ)(hc:0≤c)(hv:0≤Vcap)
    (U:SU2)(v:Fin 3→ℝ)(h:∀ i,|v i|≤Vcap)
    (hsmall:6*Vcap*c≤b*t):
    b*t*chord U/2≤directEnergy (b*t*chord U) c U v:=by
  have hpay:=mul_le_mul_of_nonneg_right hsmall (show 0≤chord U from Real.sqrt_nonneg _)
  have hcross:=physicalCrossCap c Vcap hc hv U v h
  have hsum:0≤∑ i,(v i)^2:=Finset.sum_nonneg (fun i _=>sq_nonneg _)
  unfold directEnergy
  nlinarith only [hpay,hcross,hsum]

def secondaryEnergy (mask:Bool)(e v:Fin 3→ℝ):ℝ:=
  (if mask then (∑ i,(e i)^2)/2 else 0)-(∑ i,v i*e i)+(∑ i,(v i)^2)/2

theorem retainedSecondarySquare (e v:Fin 3→ℝ):
    secondaryEnergy true e v=(∑ i,(e i-v i)^2)/2:=by
  unfold secondaryEnergy
  simp only [if_true]
  have h:(∑ i:Fin 3,(e i-v i)^2)=(∑ i,(e i)^2)-2*(∑ i,v i*e i)+(∑ i,(v i)^2):=by
    rw [Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _=>by ring)
  rw [h]
  ring

theorem omittedSecondaryLoss (e v:Fin 3→ℝ):
    -(∑ i,|v i| * |e i|)≤secondaryEnergy false e v:=by
  have h:(∑ i,v i*e i)≤∑ i,|v i| * |e i|:=by
    apply Finset.sum_le_sum
    intro i _
    rw [←abs_mul]
    exact le_abs_self _
  have hn:0≤∑ i,(v i)^2:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  unfold secondaryEnergy
  simp only [Bool.false_eq_true,if_false]
  linarith only [h,hn]

def actualCoarseDirect (U:SU2)(c b t:ℝ):ℝ:=
  c^2*(clamp t (chord U)-(clamp t (chord U))^2/2)*(∑ i,(curvature U i)^2)-
    clipped (c^2) b t (chord U)

theorem clampBounds (t r:ℝ)(ht:0≤t)(hr:0≤r):0≤clamp t r ∧ clamp t r≤1:=by
  unfold clamp
  split
  · simp
  · exact ⟨le_min (by norm_num) (div_nonneg ht hr),min_le_left _ _⟩

theorem clampSmall (t r:ℝ)(hr:0≤r)(h:r≤t):clamp t r=1:=by
  unfold clamp
  split
  · rfl
  · rw [min_eq_left]
    exact (le_div_iff₀ (lt_of_le_of_ne hr (Ne.symm ‹r≠0›))).2 (by simpa using h)

theorem clampLarge (t r:ℝ)(ht:0≤t)(h:t<r):clamp t r=t/r:=by
  have hr:0<r:=ht.trans_lt h
  unfold clamp
  rw [if_neg (ne_of_gt hr),min_eq_right]
  exact (div_le_iff₀ hr).2 (by simpa using h.le)

theorem physicalCoarseSmall (U:SU2)(c b t:ℝ)(h:chord U≤t):
    actualCoarseDirect U c b t= -c^2*chord U^4/8:=by
  rw [actualCoarseDirect,clampSmall t (chord U) (Real.sqrt_nonneg _) h,curvature_chord_exact,clipped,if_pos h]
  ring

theorem physicalCoarseMedium (U:SU2)(c b t:ℝ)(ht:0≤t)
    (h:t<chord U)(hu:chord U≤1)(hb:b≤c^2/8):
    c^2*t*chord U/4≤actualCoarseDirect U c b t:=by
  let u:=chord U
  let a:=clamp t u
  have h0:0<u:=ht.trans_lt h
  have ha:0≤a ∧ a≤1:=clampBounds t u ht h0.le
  have hprod:a*u=t:=by dsimp [a]; rw [clampLarge t u ht h]; exact div_mul_cancel₀ _ h0.ne'
  have hksq:(3/4:ℝ)*u^2≤∑ i:Fin 3,(curvature U i)^2:=by
    rw [curvature_chord_exact]
    change (3/4:ℝ)*u^2≤u^2-u^4/4
    have hs:u^2≤1:=by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0≤1+u by positivity)]
    have hh:=mul_le_mul_of_nonneg_left hs (sq_nonneg u)
    nlinarith only [hh]
  have hk0:0≤∑ i:Fin 3,(curvature U i)^2:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hh:a/2≤a-a^2/2:=by nlinarith [mul_nonneg ha.1 (sub_nonneg.mpr ha.2)]
  have hstep:(a/2)*(3/4*u^2)≤(a-a^2/2)*(∑ i:Fin 3,(curvature U i)^2):=
    (mul_le_mul_of_nonneg_left hksq (div_nonneg ha.1 (by norm_num))).trans (mul_le_mul_of_nonneg_right hh hk0)
  have hp:=mul_le_mul_of_nonneg_left hstep (sq_nonneg c)
  have hc:=mul_le_mul_of_nonneg_right hb (mul_nonneg ht h0.le)
  unfold actualCoarseDirect clipped
  rw [if_neg (not_le_of_gt h)]
  change c^2*t*u/4 ≤ c^2*(a-a^2/2)*(∑ i:Fin 3,(curvature U i)^2)-b*t*u
  have hrewrite:c^2*((a/2)*(3/4*u^2))=3*c^2*t*u/8:=by
    calc
      _ = 3*c^2*(a*u)*u/8 :=by ring
      _ = _ :=by rw [hprod]
  rw [hrewrite] at hp
  nlinarith only [hp,hc]

theorem physicalCoarseLarge (U:SU2)(c b t:ℝ)(ht:0≤t)(h:t<chord U):
    -b*t*chord U≤actualCoarseDirect U c b t:=by
  have ha:=clampBounds t (chord U) ht (Real.sqrt_nonneg _)
  have h1:0≤clamp t (chord U)-(clamp t (chord U))^2/2:=by
    nlinarith [mul_nonneg ha.1 (sub_nonneg.mpr ha.2)]
  have hk:0≤∑ i:Fin 3,(curvature U i)^2:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  unfold actualCoarseDirect clipped
  rw [if_neg (not_le_of_gt h)]
  have hz:=mul_nonneg (mul_nonneg (sq_nonneg c) h1) hk
  nlinarith only [hz]

end
end XuGap.ActualPhysicalRowPointwisePrice851
#print axioms XuGap.ActualPhysicalRowPointwisePrice851.directQuadraticGap
#print axioms XuGap.ActualPhysicalRowPointwisePrice851.physicalQuadraticStrong
#print axioms XuGap.ActualPhysicalRowPointwisePrice851.physicalLinearStrong
#print axioms XuGap.ActualPhysicalRowPointwisePrice851.retainedSecondarySquare
#print axioms XuGap.ActualPhysicalRowPointwisePrice851.omittedSecondaryLoss
#print axioms XuGap.ActualPhysicalRowPointwisePrice851.physicalCoarseSmall
#print axioms XuGap.ActualPhysicalRowPointwisePrice851.physicalCoarseMedium
#print axioms XuGap.ActualPhysicalRowPointwisePrice851.physicalCoarseLarge
