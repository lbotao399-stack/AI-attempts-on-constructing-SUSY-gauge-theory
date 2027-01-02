import OriginalActualPhysicalRowPriceBinding851

/-! Original Corollary10.4: genuine annular direct/noise/transported
square, subtract precisely the actual selected affine square. The
true row/affine row share actual v,z carry; their O(t) value and
O(t²) difference are the actual protected Taylor donor. -/
namespace XuGap.ActualAnnularAffineReserve851
open ActualPhysicalRowPriceBinding851 ActualPhysicalRowsBuild851 ActualPhysicalRowPointwisePrice851
 ActualNativeCurvatureChord851 ActualSixPhysicalRows851
open scoped BigOperators Matrix
noncomputable section

theorem squareDifferenceLower (a b A E:ℝ)(_hA:0≤A)(ha:|a|≤A)(hb:|b|≤A)(he:|a-b|≤E):
    -A*E≤a^2/2-b^2/2:=by
  have hsum:|a+b|≤2*A:=(abs_add_le a b).trans (by linarith only [ha,hb])
  have hmul:|(a-b)*(a+b)|≤E*(2*A):=by
    rw [abs_mul]
    exact mul_le_mul he hsum (abs_nonneg _) ((abs_nonneg _).trans he)
  have heq:(a-b)*(a+b)=a^2-b^2:=by ring
  rw [heq] at hmul
  have hh:-(E*(2*A))≤a^2-b^2:=(neg_le_neg hmul).trans (neg_abs_le _)
  linarith only [hh]

variable {F B C K:Type}[Fintype F][Fintype B][Fintype C][Fintype K][DecidableEq F][DecidableEq C]
 {n m:ℕ}[NeZero n][NeZero m]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))

def trueFineResidual (p:F)(i:Fin 2)(c:Fin 3):ℝ:=X.eval.fine (p,i,c)-pull X.eval (.inl (p,i,c))
def trueNoiseResidual (b:B)(c:Fin 3):ℝ:=X.eval.noise (b,c)-pull X.eval (.inr (b,c))

omit [Fintype B] [Fintype K] [DecidableEq F] [DecidableEq C] in
theorem actualAnnularFineSquare (p:F)(hcd:0≤X.cd)(hweak:chord (X.fineGroup p)≤X.t)(hm:X.eval.mask p=true):
    fineEnergy X.eval p=(∑ i:Fin 2,∑ c:Fin 3,(trueFineResidual X p i c)^2)/2+
      X.cd*chord (X.fineGroup p)^4/8:=by
  rw [evalFineRow X p hcd,clipped,if_pos hweak,hm,retainedSecondarySquare,directQuadraticGap,Real.sq_sqrt hcd]
  unfold trueFineResidual
  simp only [Fin.sum_univ_two]
  have hdir(c:Fin 3):X.eval.fine (p,0,c)=Real.sqrt X.cd*curvature (X.fineGroup p) c:=by
    simp [Input.eval,physicalRows,faceK,Input.fineGroup]
  simp only [hdir]
  ring

omit [Fintype B] [Fintype K] [DecidableEq F] [DecidableEq C] in
theorem actualAnnularNoiseSquare (b:B)(hκ:0≤X.κ):
    noiseEnergy X.eval b=(∑ c:Fin 3,(trueNoiseResidual X b c)^2)/2+
      X.κ*chord (X.noiseGroup b)^4/8:=by
  rw [evalNoiseRow X b hκ,directQuadraticGap,Real.sq_sqrt hκ]
  unfold trueNoiseResidual
  have hdir(c:Fin 3):X.eval.noise (b,c)=Real.sqrt X.κ*curvature (X.noiseGroup b) c:=by
    simp [Input.eval,physicalRows,Input.noiseGroup]
  simp only [hdir]

omit [Fintype B] [Fintype K] [DecidableEq F] [DecidableEq C] in
theorem actualAnnularFineAffine (p:F)(aff:Fin 2→Fin 3→ℝ)(selected:Bool)(A E:ℝ)
    (hcd:0≤X.cd)(hweak:chord (X.fineGroup p)≤X.t)(hm:X.eval.mask p=true)
    (hA:0≤A)(hE:0≤E)(hTrue:∀ i c,|trueFineResidual X p i c|≤A)
    (hAff:∀ i c,|aff i c|≤A)(hErr:∀ i c,|trueFineResidual X p i c-aff i c|≤E):
    -(6*A*E)≤fineEnergy X.eval p-(if selected then (∑ i:Fin 2,∑ c:Fin 3,(aff i c)^2)/2 else 0):=by
  rw [actualAnnularFineSquare X p hcd hweak hm]
  cases selected
  · simp
    have h0:0≤∑ i:Fin 2,∑ c:Fin 3,(trueFineResidual X p i c)^2:=Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun c _=>sq_nonneg _))
    have h1:0≤X.cd*chord (X.fineGroup p)^4/8:=by positivity
    have h2:0≤6*A*E:=by positivity
    simp only [Fin.sum_univ_two] at h0
    linarith only [h0,h1,h2]
  · simp only [if_true]
    have hh:(∑ i:Fin 2,∑ c:Fin 3,-A*E)≤∑ i:Fin 2,∑ c:Fin 3,((trueFineResidual X p i c)^2/2-(aff i c)^2/2):=by
      exact Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun c _=>squareDifferenceLower _ _ A E hA (hTrue i c) (hAff i c) (hErr i c)))
    simp only [Finset.sum_sub_distrib,←Finset.sum_div] at hh
    have h1:0≤X.cd*chord (X.fineGroup p)^4/8:=by positivity
    simp [Finset.sum_const,nsmul_eq_mul] at hh
    simp only [Fin.sum_univ_two]
    linarith only [hh,h1]

omit [Fintype B] [Fintype K] [DecidableEq F] [DecidableEq C] in
theorem actualAnnularNoiseAffine (b:B)(aff:Fin 3→ℝ)(selected:Bool)(A E:ℝ)
    (hκ:0≤X.κ)(hA:0≤A)(hE:0≤E)(hTrue:∀ c,|trueNoiseResidual X b c|≤A)
    (hAff:∀ c,|aff c|≤A)(hErr:∀ c,|trueNoiseResidual X b c-aff c|≤E):
    -(3*A*E)≤noiseEnergy X.eval b-(if selected then (∑ c:Fin 3,(aff c)^2)/2 else 0):=by
  rw [actualAnnularNoiseSquare X b hκ]
  cases selected
  · simp
    have h0:0≤∑ c:Fin 3,(trueNoiseResidual X b c)^2:=Finset.sum_nonneg (fun c _=>sq_nonneg _)
    have h1:0≤X.κ*chord (X.noiseGroup b)^4/8:=by positivity
    have h2:0≤3*A*E:=by positivity
    linarith only [h0,h1,h2]
  · simp only [if_true]
    have hh:(∑ c:Fin 3,-A*E)≤∑ c:Fin 3,((trueNoiseResidual X b c)^2/2-(aff c)^2/2):=by
      exact Finset.sum_le_sum (fun c _=>squareDifferenceLower _ _ A E hA (hTrue c) (hAff c) (hErr c))
    simp only [Finset.sum_sub_distrib,←Finset.sum_div] at hh
    have h1:0≤X.κ*chord (X.noiseGroup b)^4/8:=by positivity
    simp [Finset.sum_const,nsmul_eq_mul] at hh
    linarith only [hh,h1]

end
end XuGap.ActualAnnularAffineReserve851
#print axioms XuGap.ActualAnnularAffineReserve851.squareDifferenceLower
#print axioms XuGap.ActualAnnularAffineReserve851.actualAnnularFineSquare
#print axioms XuGap.ActualAnnularAffineReserve851.actualAnnularNoiseSquare
#print axioms XuGap.ActualAnnularAffineReserve851.actualAnnularFineAffine
#print axioms XuGap.ActualAnnularAffineReserve851.actualAnnularNoiseAffine
