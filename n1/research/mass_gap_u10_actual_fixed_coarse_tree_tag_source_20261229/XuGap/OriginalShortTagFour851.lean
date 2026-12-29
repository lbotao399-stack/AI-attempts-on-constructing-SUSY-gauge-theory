import XuGap.OriginalShortTagCumulant851
import Mathlib.Tactic.Ring
namespace XuGap.NativeSchwartz
noncomputable section
open scoped BigOperators
variable {τ:Type} [Fintype τ]
/-- Actual positive normalized finite tree-tag probability. -/
theorem originalShortTagMeanBound851 (p:τ→ℝ)(hp:∑ t,p t=1)(hpos:∀ t,0≤p t)
    (a:τ→ℂ)(r:ℝ)(ha:∀ t,‖a t‖≤r):
    ‖originalShortTagMean851 p a‖≤r:=by
  unfold originalShortTagMean851
  calc
    _≤∑ t,‖(p t:ℂ)*a t‖:=norm_sum_le _ _
    _≤∑ t,p t*r:=by
      apply Finset.sum_le_sum
      intro t _
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hpos t)]
      exact mul_le_mul_of_nonneg_left (ha t) (hpos t)
    _=_:=by rw [←Finset.sum_mul,hp,one_mul]
/-- Actual full-kernel values A and B are independent of the tree-tagg
so both conditional remainder factors are small after centering. -/
theorem originalShortTagCovBound851 (p:τ→ℝ)(hp:∑ t,p t=1)(hpos:∀ t,0≤p t)
    (a b:τ→ℂ)(A B:ℂ)(r s:ℝ)(hr:0≤r)
    (ha:∀ t,‖a t-A‖≤r)(hb:∀ t,‖b t-B‖≤s):
    ‖originalShortTagCov851 p a b‖≤2*r*s:=by
  rw [originalShortTagCovCenter851 p hp a b A B]
  unfold originalShortTagCov851
  have hprod:∀ t,‖(a t-A)*(b t-B)‖≤r*s:=by
    intro t
    rw [norm_mul]
    exact mul_le_mul (ha t) (hb t) (norm_nonneg _) hr
  calc
    _≤‖originalShortTagMean851 p (fun t=>(a t-A)*(b t-B))‖+
      ‖originalShortTagMean851 p (fun t=>a t-A)*originalShortTagMean851 p (fun t=>b t-B)‖:=norm_sub_le _ _
    _≤r*s+r*s:=by
      rw [norm_mul]
      exact add_le_add (originalShortTagMeanBound851 p hp hpos _ _ hprod)
        (mul_le_mul (originalShortTagMeanBound851 p hp hpos _ _ ha)
          (originalShortTagMeanBound851 p hp hpos _ _ hb) (norm_nonneg _) hr)
    _=_:=by ring
/-- Literal fixed four-odd-label signed partitions of the original
conditional moment. Conditional odd blocks are zero; the three
unchanged ordering signs are exact inputs. This is law of total
cumulance after integrating the SAME finite tree-tag law. -/
theorem originalShortTagFourIdentity851 (p:τ→ℝ)
    (m₄ c₄:τ→ℂ)(a b:Fin 3→τ→ℂ)(sgn:Fin 3→ℂ)
    (hM:∀ t,m₄ t=c₄ t+∑ i,sgn i*(a i t*b i t)):
    originalShortTagMean851 p m₄-∑ i,sgn i*(originalShortTagMean851 p (a i)*originalShortTagMean851 p (b i))=
      originalShortTagMean851 p c₄+∑ i,sgn i*originalShortTagCov851 p (a i) (b i):=by
  unfold originalShortTagCov851 originalShortTagMean851
  simp_rw [hM,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.mul_sum]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)]
  simp_rw [show ∀ t:τ,∀ i:Fin 3,(p t:ℂ)*(sgn i*(a i t*b i t))=sgn i*((p t:ℂ)*(a i t*b i t)) by intro t i;ring,←Finset.mul_sum]
  ring
#print axioms originalShortTagMeanBound851
#print axioms originalShortTagCovBound851
#print axioms originalShortTagFourIdentity851
end
end XuGap.NativeSchwartz
