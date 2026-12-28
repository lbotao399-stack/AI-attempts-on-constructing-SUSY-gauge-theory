import XuGap.ActualMagneticTransportedConvolution
import XuGap.NativeExactEndpointSum947
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
namespace XuGap.NativeTransportedFieldRegroup947
noncomputable section
open scoped BigOperators
open XuGap.ActualMagneticTransportedConvolution XuGap.NativeExactEndpointSum947
variable {I L E:Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem transportedKernel_field_apply (shift:I→L→I)
    (T:I→L→(E→L[ℂ]E)) (K:L→(E→L[ℂ]E))
    (hT:∀ x r,‖T x r‖≤1) (hK:Summable (fun r=>‖K r‖))
    (v:I→E) (x:I):
    (∑ y:I,transportedKernel shift T K x y (v y))=
      ∑' r:L,(K r) ((T x r) (v (shift x r))) :=by
  let f (r:L):E:=(K r) ((T x r) (v (shift x r)))
  let g (y:I) (r:L):E→L[ℂ]E:=if shift x r=y then K r*T x r else 0
  have hs (y:I):Summable (g y):=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _=>norm_nonneg _)
      (transportedKernel_term_norm shift T K hT x y) hK)
  let C:ℝ:=∑ y:I,‖v y‖
  have hv(y:I):‖v y‖≤C:=Finset.single_le_sum (fun y _=>norm_nonneg _) (Finset.mem_univ y)
  have hV(r:L):‖T x r (v (shift x r))‖≤C:=
    ((T x r).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) (hT x r)).trans (hv _))
  have hf:Summable (fun r:L=>‖f r‖):=Summable.of_nonneg_of_le
    (fun r=>norm_nonneg _) (fun r=>((K r).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hV r) (norm_nonneg _))) (hK.mul_right C)
  have he (y:I):transportedKernel shift T K x y (v y)=∑' r:L,if shift x r=y then f r else 0:=by
    let ev:(E→L[ℂ]E)→L[ℂ]E:=ContinuousLinearMap.apply ℂ E (v y)
    change ev (∑' r:L,g y r)=_
    rw [ev.map_tsum (hs y)]
    apply tsum_congr
    intro r
    by_cases h:shift x r=y
    · subst y
      simp only [ev,g,f,if_pos rfl,ContinuousLinearMap.mul_apply]
      rfl
    · simp [ev,g,h]
  simp_rw [he]
  exact exact_endpoint_sum (shift x) f hf

end
end XuGap.NativeTransportedFieldRegroup947
#print axioms XuGap.NativeTransportedFieldRegroup947.transportedKernel_field_apply
