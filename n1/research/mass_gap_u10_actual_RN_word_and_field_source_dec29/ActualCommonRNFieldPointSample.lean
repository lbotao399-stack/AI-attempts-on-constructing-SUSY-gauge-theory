import XuGap.ActualCommonRNPointRectangle
import XuGap.ActualCommonRNCoreFieldAssembly
import Mathlib.MeasureTheory.Integral.DominatedConvergence
noncomputable section
open Filter Topology Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate SchwartzMap
namespace XuGap
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (R:UnitResolution H) (P:PointForm R.pieces)
  (C:ℕ→H→L[ℂ]H) (m:ℕ) (K:ℝ) (hK:0≤K)
  (hC:∀ j,‖C j‖≤K*(1+(j:ℝ))^m)
  (hCont:∀ j k (u v:H),Continuous fun x=>⟪u,P.block x j k v⟫_ℂ)

include hK hC hCont in
/-- The same literal compact sample on each original finite energy
band gives the full reconstructed field/point sample, not a new law. -/
theorem actualRNFieldPointSample (f:𝓢(Momentum, ℂ)) (hf:HasCompactSupport (⇑f:Momentum→ℂ))
    (u v:R.smooth)
    (hSample:∀ j k,⟪R.band j u,C k (R.band k v)⟫_ℂ=
      ∫ x,f x*⟪R.band j u,P.block x j k (R.band k v)⟫_ℂ):
    ⟪(u:H),actualRNFieldTotal R C v⟫_ℂ=∫ x,f x*P.read x u v:=by
  let G (n:ℕ) (x:Momentum):ℂ:=f x*(∑ j∈range n,∑ k∈range n,⟪R.pieces.piece j u,P.block x j k (R.pieces.piece k v)⟫_ℂ)
  let b:ℝ:=4*P.C*R.pieces.p (P.m+2) u*R.pieces.p (P.m+2) v
  have hContG:∀ n,Continuous (G n):=by
    intro n
    exact f.continuous.mul (continuous_finset_sum _ fun j _=>continuous_finset_sum _ fun k _=>hCont j k (R.pieces.piece j u) (R.pieces.piece k v))
  have hb:Integrable (fun x:Momentum=>‖f x‖*b):=
    (f.continuous.norm.integrable_of_hasCompactSupport hf.norm).mul_const b
  have hInt:Tendsto (fun n:ℕ=>∫ x,G n x) atTop (𝓝 (∫ x,f x*P.read x u v)):=by
    refine tendsto_integral_of_dominated_convergence (fun x=>‖f x‖*b)
      (fun n=>(hContG n).aestronglyMeasurable) hb (fun n=>Eventually.of_forall fun x=>?_) (Eventually.of_forall fun x=>?_)
    · rw [show G n x=f x*(∑ j∈range n,∑ k∈range n,⟪R.pieces.piece j u,P.block x j k (R.pieces.piece k v)⟫_ℂ) from rfl,norm_mul]
      exact mul_le_mul_of_nonneg_left (actualRNPointRectangle_bound P x u v n) (norm_nonneg _)
    · exact (P.resolve x u v).const_mul (f x)
  have hPairInt (j k:ℕ):Integrable (fun x:Momentum=>f x*⟪R.band j u,P.block x j k (R.band k v)⟫_ℂ):=
    (f.continuous.mul (hCont j k (R.band j u) (R.band k v))).integrable_of_hasCompactSupport hf.mul_right
  have hEq:∀ n:ℕ, ⟪∑ j∈range n,R.band j u,∑ k∈range n,C k (R.band k v)⟫_ℂ=∫ x,G n x:=by
    intro n
    simp only [sum_inner,inner_sum,hSample]
    unfold G
    simp only [UnitResolution.pieces,LinearMap.comp_apply,Submodule.subtype_apply,ContinuousLinearMap.coe_coe,Finset.mul_sum]
    rw [integral_finset_sum]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [integral_finset_sum _ (fun k _=>hPairInt j k)]
    · intro j _
      exact integrable_finset_sum _ fun k _=>hPairInt j k
  have hCv:Tendsto (fun n:ℕ=>∑ k∈range n,C k (R.band k v)) atTop (𝓝 (actualRNFieldTotal R C v)):=
    (actualRNFieldColumn_summable R C m K hK hC v).hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique ((R.exhaustive u).inner hCv) (hInt.congr' (Eventually.of_forall fun n=>(hEq n).symm))

#print axioms XuGap.actualRNFieldPointSample
end XuGap
