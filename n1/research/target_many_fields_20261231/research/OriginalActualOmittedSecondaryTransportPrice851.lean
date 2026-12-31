import OriginalActualPhysicalCarryPrice851
import OriginalActualNativeFaceSelectorBall851

/-! The actual omitted transported secondary rows of (10.9) are
paid by the literal ell row and column absolute prices, the actual
clipped carry, and the true relaxed selector witness count. -/
namespace XuGap.ActualOmittedSecondaryTransportPrice851
open ActualNativeCurvatureChord851 ActualPhysicalRowsBuild851
 ActualPhysicalRowPointwisePrice851 ActualSixPhysicalRows851
 ActualPhysicalRowPriceBinding851 ActualPhysicalCarryPrice851
open scoped Matrix BigOperators
noncomputable section
variable {F:Type} [Fintype F] [DecidableEq F]
variable (D:Finset F) (U:F→ActualFiniteSU2OverlapU01.SU2)
variable (ell:Matrix (F×Fin 3) (F×Fin 3) ℝ)
def e (p:F)(a:Fin 3):ℝ:=
  (ell*ᵥ(fun q:F×Fin 3=>curvature (U q.1) q.2)) (p,a)
def excess (t:ℝ)(q:F):ℝ:=if t<chord (U q) then chord (U q) else 0

omit [DecidableEq F] in
theorem eAbs (p:F)(a:Fin 3):
    |e U ell p a|≤∑ q:F×Fin 3,|ell (p,a) q| *chord (U q.1):=by
  unfold e Matrix.mulVec dotProduct
  calc
    _ ≤ ∑ q:F×Fin 3,|ell (p,a) q*curvature (U q.1) q.2|:=Finset.abs_sum_le_sum_abs _ _
    _ = ∑ q:F×Fin 3,|ell (p,a) q| * |curvature (U q.1) q.2|:=by simp only [abs_mul]
    _ ≤ _:=Finset.sum_le_sum (fun q _=>mul_le_mul_of_nonneg_left (curvatureAbs _ _) (abs_nonneg _))

omit [DecidableEq F] in
theorem splitAbs (t C:ℝ)(ht:0≤t)(p:F)(a:Fin 3)
    (hrow:∑ q:F×Fin 3,|ell (p,a) q|≤C):
    |e U ell p a|≤t*C+∑ q:F×Fin 3,|ell (p,a) q| *excess U t q.1:=by
  refine (eAbs U ell p a).trans ?_
  have hq(q:F):chord (U q)≤t+excess U t q:=by
    unfold excess
    split
    · linarith
    · simp only [add_zero]; linarith
  calc
    _ ≤ ∑ q:F×Fin 3,|ell (p,a) q| *(t+excess U t q.1):=
      Finset.sum_le_sum (fun q _=>mul_le_mul_of_nonneg_left (hq q.1) (abs_nonneg _))
    _ = t*(∑ q:F×Fin 3,|ell (p,a) q|)+∑ q:F×Fin 3,|ell (p,a) q| *excess U t q.1:=by
      simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl (fun _ _=>by ring)
    _ ≤ _:=add_le_add (mul_le_mul_of_nonneg_left hrow ht) le_rfl

omit [Fintype F] [DecidableEq F] in
theorem excessNonneg (t:ℝ)(q:F):0≤excess U t q:=by
  unfold excess
  split
  · exact Real.sqrt_nonneg _
  · exact le_rfl

omit [DecidableEq F] in
/-- Actual strong targets are counted once by the physical column sum;
all colors remain original Fin3 slots. -/
theorem transportAbsTotal (t C:ℝ)(ht:0≤t)
    (hrow:∀ p:F,∀ a:Fin 3,∑ q:F×Fin 3,|ell (p,a) q|≤C)
    (hcol:∀ q:F×Fin 3,∑ p:F×Fin 3,|ell p q|≤C):
    (∑ p∈D,∑ a:Fin 3,|e U ell p a|)≤3*t*C*D.card+
      3*C*(∑ q∈ActualFailedSelectorWitnessPrice851.strong t (fun q=>chord (U q)),chord (U q)):=by
  have hA:(∑ p∈D,∑ a:Fin 3,|e U ell p a|)≤
      ∑ p∈D,∑ a:Fin 3,(t*C+∑ q:F×Fin 3,|ell (p,a) q| *excess U t q.1):=
    Finset.sum_le_sum (fun p _=>Finset.sum_le_sum (fun a _=>splitAbs U ell t C ht p a (hrow p a)))
  have hp(q:F×Fin 3):
      (∑ p∈D,∑ a:Fin 3,|ell (p,a) q|)≤C:=by
    calc
      _ ≤ ∑ p:F,∑ a:Fin 3,|ell (p,a) q|:=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun p _ _=>Finset.sum_nonneg (fun a _=>abs_nonneg _))
      _ = ∑ p:F×Fin 3,|ell p q|:=by rw [Fintype.sum_prod_type]
      _ ≤ C:=hcol q
  have hB:(∑ p∈D,∑ a:Fin 3,∑ q:F×Fin 3,|ell (p,a) q| *excess U t q.1)≤
      C*(∑ q:F×Fin 3,excess U t q.1):=by
    calc
      _ = ∑ p∈D,∑ q:F×Fin 3,∑ a:Fin 3,|ell (p,a) q| *excess U t q.1:=by
        apply Finset.sum_congr rfl
        intro p _
        exact Finset.sum_comm
      _ = ∑ q:F×Fin 3,∑ p∈D,∑ a:Fin 3,|ell (p,a) q| *excess U t q.1:=Finset.sum_comm
      _ = ∑ q:F×Fin 3,(∑ p∈D,∑ a:Fin 3,|ell (p,a) q|)*excess U t q.1:=by
        apply Finset.sum_congr rfl
        intro q _
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun p _=>by rw [Finset.sum_mul])
      _ ≤ _:=by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum (fun q _=>mul_le_mul_of_nonneg_right (hp q) (excessNonneg U t q.1))
  have hE:(∑ q:F×Fin 3,excess U t q.1)=
      3*(∑ q∈ActualFailedSelectorWitnessPrice851.strong t (fun q=>chord (U q)),chord (U q)):=by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const,nsmul_eq_mul]
    rw [←Finset.mul_sum]
    congr 1
    simp [excess,ActualFailedSelectorWitnessPrice851.strong,Finset.sum_filter]
  rw [hE] at hB
  have hConst:(∑ p∈D,∑ a:Fin 3,(t*C))=3*t*C*D.card:=by
    simp [Finset.sum_const,nsmul_eq_mul]
    ring
  have hsplit:(∑ p∈D,∑ a:Fin 3,(t*C+∑ q:F×Fin 3,|ell (p,a) q| *excess U t q.1))=
      (∑ p∈D,∑ a:Fin 3,(t*C))+
      (∑ p∈D,∑ a:Fin 3,∑ q:F×Fin 3,|ell (p,a) q| *excess U t q.1):=by
    simp only [Finset.sum_add_distrib]
  rw [hsplit,hConst] at hA
  nlinarith only [hA,hB]

end
end XuGap.ActualOmittedSecondaryTransportPrice851
#print axioms XuGap.ActualOmittedSecondaryTransportPrice851.eAbs
#print axioms XuGap.ActualOmittedSecondaryTransportPrice851.splitAbs
#print axioms XuGap.ActualOmittedSecondaryTransportPrice851.transportAbsTotal
