import XuGap.ShortBump
import Mathlib.MeasureTheory.Integral.Prod
noncomputable section
open MeasureTheory Filter Topology Set
namespace XuGap
/-- Primary Matching (3), the literal reflected F·X diagonal:
one spatial-plane curvature factor, one reflected spin factor,
and three identical native colors, in their fixed units. -/
theorem actualFreeOddAxisCoefficient (r:ℝ) (hr:0<r):
    3*(4/(Real.pi^2*r^4))*(1/(Real.pi^2*r^3))=12/(Real.pi^4*r^7):=by
  have hp:Real.pi≠0:=Real.pi_pos.ne'
  have hR:r≠0:=hr.ne'
  field_simp
  ring
theorem actualFreeOddAxisCoefficient_pos (r:ℝ) (hr:0<r):
    0<12/(Real.pi^4*r^7):=by positivity

/-- A single genuine reflected kernel has a positive normalized
smooth product profile, fixed inside the given open positive-time
region. Only continuity at its nonzero diagonal point is needed,
not arbitrary coincident-field behavior. -/
theorem actualFreeOddPositiveProfile (K:Momentum×Momentum→ℝ)
    (hK:Measurable K) (a:Momentum) (U:Set Momentum) (hU:IsOpen U) (ha:a∈U)
    (hC:ContinuousAt K (a,a)) (hPos:0<K (a,a)):
    ∃ b:ContDiffBump a, tsupport (b.normed volume)⊆U ∧
      Integrable (fun p:Momentum×Momentum=>b.normed volume p.1*b.normed volume p.2*K p)
        ((volume:Measure Momentum).prod volume) ∧
      K (a,a)/2≤∫ p:Momentum×Momentum,b.normed volume p.1*b.normed volume p.2*K p
         ∂((volume:Measure Momentum).prod volume):=by
  obtain ⟨δ,hδ,hδK⟩:=Metric.continuousAt_iff.mp hC (K (a,a)/2) (half_pos hPos)
  obtain ⟨r,hr,hrU⟩:=Metric.isOpen_iff.mp hU a ha
  let d:=min δ r/2
  have hd:0<d:=half_pos (lt_min hδ hr)
  have hdδ:d<δ:=(half_lt_self (lt_min hδ hr)).trans_le (min_le_left _ _)
  have hdr:d<r:=(half_lt_self (lt_min hδ hr)).trans_le (min_le_right _ _)
  let b:ContDiffBump a:=⟨d/2,d,half_pos hd,half_lt_self hd⟩
  let g:=b.normed volume
  let w:=fun p:Momentum×Momentum=>g p.1*g p.2
  let μ:Measure (Momentum×Momentum):=(volume:Measure Momentum).prod volume
  have hg(x:Momentum):0≤g x:=b.nonneg_normed x
  have hw(p:Momentum×Momentum):0≤w p:=mul_nonneg (hg _) (hg _)
  have hm(x:Momentum)(hx:g x≠0):dist x a<d:=by
    have he:x∈Function.support (b.normed volume):=hx
    rw [b.support_normed_eq] at he
    exact Metric.mem_ball.mp he
  have hc(p:Momentum×Momentum)(hp:w p≠0):
      |K p-K (a,a)|<K (a,a)/2:=by
    have h1:g p.1≠0:=fun h=>hp (by simp [w,h])
    have h2:g p.2≠0:=fun h=>hp (by simp [w,h])
    have ht:dist p (a,a)<δ:=by rw [Prod.dist_eq];exact max_lt ( (hm _ h1).trans hdδ) ((hm _ h2).trans hdδ)
    simpa [Real.dist_eq] using hδK ht
  have hI:Integrable w μ:=b.integrable_normed.mul_prod b.integrable_normed
  have hInt:Integrable (fun p=>w p*K p) μ:=by
    apply (hI.mul_const (2*K (a,a))).mono'
    · exact (hI.aestronglyMeasurable.mul hK.aestronglyMeasurable)
    · exact Eventually.of_forall fun p=>by
        by_cases he:w p=0
        · simp [he]
        have hk:=abs_lt.mp (hc p he)
        rw [norm_mul,Real.norm_eq_abs (w p),abs_of_nonneg (hw p),Real.norm_eq_abs (K p)]
        apply mul_le_mul_of_nonneg_left _ (hw p)
        exact abs_le.mpr ⟨by linarith [hk.1],by linarith [hk.2]⟩
  have hL:∀ p,w p*(K (a,a)/2)≤w p*K p:=by
    intro p
    by_cases he:w p=0
    · simp [he]
    exact mul_le_mul_of_nonneg_left (by linarith [(abs_lt.mp (hc p he)).1]) (hw p)
  have hM:∫ p,w p ∂μ=1:=by
    change (∫ p:Momentum×Momentum,g p.1*g p.2 ∂μ)=1
    rw [integral_prod_mul,b.integral_normed,mul_one]
  have he:=integral_mono (hI.mul_const (K (a,a)/2)) hInt hL
  rw [integral_mul_const,hM,one_mul] at he
  refine ⟨b,?_,hInt,he⟩
  apply (closure_minimal ?_ Metric.isClosed_closedBall).trans
  · exact (Metric.closedBall_subset_ball hdr).trans hrU
  · intro x hx
    exact Metric.mem_closedBall.mpr (hm x hx).le

#print axioms XuGap.actualFreeOddAxisCoefficient
#print axioms XuGap.actualFreeOddAxisCoefficient_pos
#print axioms XuGap.actualFreeOddPositiveProfile
end XuGap
