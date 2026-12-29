import XuGap.ActualOriginalShortNoiseEnvelope
import XuGap.OriginalShortGaussianDiagWick851
namespace XuGap.NativeSchwartz
noncomputable section
open MeasureTheory
open scoped BigOperators
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "G" => originalShortGaussianDiagWeight851 (fun _ : ι=>1)
/-- Exact fixed power integrability in the true original whitened
factor and actual finite roster, including empty roster. -/
theorem actualOriginalShortNoiseEnvelopeIntegral (k:ℕ):
    Integrable (fun z:ι→ℝ=>(1+∑ i,(z i)^2)^(k+1)*G z) ∧
    (∫ z:ι→ℝ,(1+∑ i,(z i)^2)^(k+1)*G z)≤
      ((Fintype.card ι:ℝ)+1)^k *
        ((∫ z:ι→ℝ,G z)+∑ i,∫ z:ι→ℝ,(z i)^(2*(k+1))*G z):=by
  have hG:Integrable G:=by
    rw [show G = originalShortGaussianDiagWord851 (fun _ : ι=>1) [] by funext z; simp [originalShortGaussianDiagWord851]]
    exact (originalShortGaussianDiagIntegrable851 (fun _ : ι=>1) (fun _=>by norm_num) ([]:List ι))
  have hI(i:ι):Integrable (fun z:ι→ℝ=>(z i)^(2*(k+1))*G z):=by
    rw [show (fun z:ι→ℝ=>(z i)^(2*(k+1))*G z)=originalShortGaussianDiagWord851 (fun _ : ι=>1) (List.replicate (2*(k+1)) i) by funext z; simp [originalShortGaussianDiagWord851,List.map_replicate,List.prod_replicate]]
    exact (originalShortGaussianDiagIntegrable851 (fun _ : ι=>1) (fun _=>by norm_num)
        (List.replicate (2*(k+1)) i))
  let C:ℝ:=((Fintype.card ι:ℝ)+1)^k
  let a:=fun z:ι→ℝ=>(1+∑ i,(z i)^2)^(k+1)*G z
  let b:=fun z:ι→ℝ=>C*(G z+∑ i,(z i)^(2*(k+1))*G z)
  have hB:Integrable b:= (hG.add (integrable_finset_sum _ (fun i _=>hI i))).const_mul _
  have hPos(z:ι→ℝ):0≤G z:=Finset.prod_nonneg (fun _ _=>Real.exp_nonneg _)
  have hA(z:ι→ℝ):0≤a z:=by
    unfold a
    exact mul_nonneg (pow_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg (fun _ _=>sq_nonneg _))) _) (hPos z)
  have hLe(z:ι→ℝ):a z≤b z:=by
    unfold a b C
    rw [←Finset.sum_mul,show G z + (∑ i,(z i)^(2*(k+1)))*G z = (1+∑ i,(z i)^(2*(k+1)))*G z by ring,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (XuGap.actualOriginalShortNoiseEnvelope z k) (hPos z)
  have hInt:Integrable a:=hB.mono' (by
    apply Measurable.aestronglyMeasurable
    unfold a originalShortGaussianDiagWeight851
    fun_prop) (.of_forall fun z=>by simpa [Real.norm_eq_abs,abs_of_nonneg (hA z)] using hLe z)
  refine ⟨hInt, ?_⟩
  calc
   _≤∫ z,b z:=integral_mono hInt hB hLe
   _=_:=by
    unfold b C
    rw [integral_const_mul,integral_add hG (integrable_finset_sum _ (fun i _=>hI i)),integral_finset_sum _ (fun i _=>hI i)]
#print axioms actualOriginalShortNoiseEnvelopeIntegral
end
end XuGap.NativeSchwartz
