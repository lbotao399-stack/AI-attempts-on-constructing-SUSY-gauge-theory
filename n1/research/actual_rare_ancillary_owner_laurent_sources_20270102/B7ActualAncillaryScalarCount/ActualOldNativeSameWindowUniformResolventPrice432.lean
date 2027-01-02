import ActualOldNativeSameWindowResolventPrice432
import ActualOldNativeInstalledDetLocalPrice432

/-! Uniform per-link local determinant logarithm price without a
midpoint-window cardinal penalty. Actual inverse columns have l²
norm ≤1/m; a two-sided absolute row/column sum of Δ pays the
scalar bilinear resolvent entry using 2|x||y|≤x²+y². The same
original finite principal window and resolvent integral are retained.
No new continuum assertion. -/
namespace Step17Source.Occupied.Marked
open Matrix MeasureTheory Set
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 2500000
variable {I:Type}[Fintype I][DecidableEq I]
theorem actualOldNativeFloorInvColumnSq432(A:Matrix I I ℝ)(m:ℝ)(hm:0<m)
    (hFloor:(A-m•(1:Matrix I I ℝ)).PosSemidef)(j:I):
    ∑i:I,(A⁻¹ i j)^2≤(1/m)^2:=by
  classical
  let v:I→ℝ:=fun k=>A⁻¹ k j
  let S:ℝ:=∑k:I,(v k)^2
  have hA:=actualOldNativePositiveFloorPosDef432 A m hm hFloor
  have hInv:A*A⁻¹=1:=Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit)
  have hv:∀k,(A*ᵥv) k=if k=j then 1 else 0:=by
    intro k
    have he:=congrArg (fun B:Matrix I I ℝ=>B k j) hInv
    simpa [Matrix.mul_apply,Matrix.mulVec,dotProduct,v,Matrix.one_apply] using he
  have hd:star v ⬝ᵥ (A*ᵥv)=v j:=by
    unfold dotProduct
    simp [hv,Pi.star_apply]
  have hs:star v ⬝ᵥ v=S:=by simp [dotProduct,S,Pi.star_apply,pow_two]
  have he:=hFloor.dotProduct_mulVec_nonneg v
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_sub,dotProduct_smul,hd,hs] at he
  have hms:m*S≤v j:=by simpa [smul_eq_mul,sub_nonneg] using he
  have hS:0≤S:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hpart:(v j)^2≤S:=Finset.single_le_sum (fun _ _=>sq_nonneg _) (Finset.mem_univ j)
  have hj:v j≤Real.sqrt S:=Real.le_sqrt_of_sq_le hpart
  have hsq:Real.sqrt S ^ 2=S:=Real.sq_sqrt hS
  have hroot:Real.sqrt S≤1/m:=by
    by_cases hz:Real.sqrt S=0
    · rw [hz];positivity
    · have hp:0<Real.sqrt S:=lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hz)
      have hh:m*(Real.sqrt S)^2≤Real.sqrt S:=by rw [hsq];exact hms.trans hj
      exact (le_div_iff₀ hm).mpr (by
        have hmon:m*Real.sqrt S≤1:=by
          apply (mul_le_mul_iff_right₀ hp).mp
          simpa [pow_two,mul_assoc,mul_comm,mul_left_comm] using hh
        linarith)
  change S≤(1/m)^2
  rw [←hsq]
  gcongr

theorem actualOldNativeFloorInvRowSq432(A:Matrix I I ℝ)(m:ℝ)(hm:0<m)
    (hFloor:(A-m•(1:Matrix I I ℝ)).PosSemidef)(i:I):
    ∑j:I,(A⁻¹ i j)^2≤(1/m)^2:=by
  have hA:=actualOldNativePositiveFloorPosDef432 A m hm hFloor
  have hSym:∀j k,A⁻¹ j k=A⁻¹ k j:=by
    have hh:=hA.isHermitian.inv
    intro j k
    simpa [Matrix.IsHermitian,Matrix.conjTranspose_apply,star_trivial] using congrArg (fun M:Matrix I I ℝ=>M k j) hh
  simp_rw [hSym i]
  exact actualOldNativeFloorInvColumnSq432 A m hm hFloor i

theorem actualOldNativeTwoSidedSchurBilinear432(A:Matrix I I ℝ)(C:ℝ)(hC:0≤C)
    (hr:∀i,∑j,|A i j|≤C)(hc:∀j,∑i,|A i j|≤C)(x y:I→ℝ):
    |∑i:I,∑j:I,x i*A i j*y j|≤
      C/2*((∑i:I,(x i)^2)+(∑j:I,(y j)^2)):=by
  calc
    _≤∑i:I,|∑j:I,x i*A i j*y j|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑i:I,∑j:I,|A i j| *((x i)^2+(y j)^2)/2:=by
      apply Finset.sum_le_sum
      intro i _
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul,abs_mul]
      have h:2*|x i| *|y j|≤(x i)^2+(y j)^2:=by nlinarith [sq_nonneg (|x i|-|y j|),sq_abs (x i),sq_abs (y j)]
      nlinarith [mul_le_mul_of_nonneg_left h (abs_nonneg (A i j))]
    _=(1/2:ℝ)*((∑i:I,(x i)^2 * (∑j:I,|A i j|))+(∑j:I,(y j)^2 * (∑i:I,|A i j|))):=by
      simp_rw [mul_add,add_div,Finset.sum_add_distrib,←Finset.sum_div]
      rw [Finset.sum_comm (f:=fun i j=>|A i j| *(y j)^2)]
      simp_rw [mul_comm (|A _ _|),←Finset.mul_sum]
      ring
    _≤_:=by
      have hx:(∑i:I,(x i)^2 * (∑j:I,|A i j|))≤C*∑i:I,(x i)^2:=by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun i _=>by rw [mul_comm C];exact mul_le_mul_of_nonneg_left (hr i) (sq_nonneg _))
      have hy:(∑j:I,(y j)^2 * (∑i:I,|A i j|))≤C*∑j:I,(y j)^2:=by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun j _=>by rw [mul_comm C];exact mul_le_mul_of_nonneg_left (hc j) (sq_nonneg _))
      linarith

theorem actualOldNativeUniformShiftedResolventEntry432(A B:Matrix I I ℝ)(m u C:ℝ)
    (hm:0<m)(hu:0≤u)(hC:0≤C)
    (hA:(A-m•(1:Matrix I I ℝ)).PosSemidef)(hB:(B-m•(1:Matrix I I ℝ)).PosSemidef)
    (hr:∀i,∑j,|(B-A) i j|≤C)(hc:∀j,∑i,|(B-A) i j|≤C)(i j:I):
    |((A+u•(1:Matrix I I ℝ))⁻¹-(B+u•(1:Matrix I I ℝ))⁻¹) i j|≤C/(m+u)^2:=by
  let U:=A+u•(1:Matrix I I ℝ)
  let V:=B+u•(1:Matrix I I ℝ)
  let μ:=m+u
  have hp:0<μ:=by dsimp [μ];linarith
  have hU:=actualOldNativeShiftedFloor432 A m u hA
  have hV:=actualOldNativeShiftedFloor432 B m u hB
  have hUp:=actualOldNativePositiveFloorPosDef432 U μ hp hU
  have hVp:=actualOldNativePositiveFloorPosDef432 V μ hp hV
  have hUi:U⁻¹*U=1:=Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hUp.isUnit)
  have hVi:V*V⁻¹=1:=Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hVp.isUnit)
  have he:U⁻¹-V⁻¹=U⁻¹*(B-A)*V⁻¹:=by
    have hdiff:B-A=V-U:=by dsimp [U,V];abel
    rw [hdiff,mul_sub,sub_mul,mul_assoc U⁻¹ V V⁻¹,hVi,mul_one,hUi,one_mul]
  change |(U⁻¹-V⁻¹) i j|≤C/μ^2
  rw [he]
  have hsum: (U⁻¹*(B-A)*V⁻¹) i j=∑k:I,∑l:I,U⁻¹ i k*(B-A) k l*V⁻¹ l j:=by
    simp only [Matrix.mul_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hsum]
  have h:=actualOldNativeTwoSidedSchurBilinear432 (B-A) C hC hr hc (fun k=>U⁻¹ i k) (fun l=>V⁻¹ l j)
  refine h.trans ?_
  have hx:=actualOldNativeFloorInvRowSq432 U μ hp hU i
  have hy:=actualOldNativeFloorInvColumnSq432 V μ hp hV j
  calc
    _≤C/2*((1/μ)^2+(1/μ)^2):=by gcongr
    _=_:=by ring

theorem actualOldNativeUniformResolventIntegralPrice432
    (A B:Matrix I I ℝ)(m C:ℝ)(hm:0<m)(hC:0≤C)
    (hA:(A-m•(1:Matrix I I ℝ)).PosSemidef)(hB:(B-m•(1:Matrix I I ℝ)).PosSemidef)
    (hr:∀i,∑j,|(B-A) i j|≤C)(hc:∀j,∑i,|(B-A) i j|≤C)(i j:I):
    |∫u:ℝ in Ioi 0,((A+u•(1:Matrix I I ℝ))⁻¹-(B+u•(1:Matrix I I ℝ))⁻¹) i j|≤C/m:=by
  let f:=fun u:ℝ=>((A+u•(1:Matrix I I ℝ))⁻¹-(B+u•(1:Matrix I I ℝ))⁻¹) i j
  have hf:=actualOldNativeSameWindowResolventDiffL1432 A B m hm hA hB i j
  obtain ⟨hd,hint⟩:=actualOldNativeShiftedInverseSquareL1432 m hm
  calc
    |∫u in Ioi (0:ℝ),f u|≤∫u in Ioi (0:ℝ),|f u|:=by
      simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm f (μ:=volume.restrict (Ioi (0:ℝ))))
    _≤∫u in Ioi (0:ℝ),C*(1/(m+u)^2):=by
      apply integral_mono_ae hf.norm (hd.const_mul C)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [show C*(1/(m+u)^2)=C/(m+u)^2 by ring]
      exact actualOldNativeUniformShiftedResolventEntry432 A B m u C hm (le_of_lt hu) hC hA hB hr hc i j
    _=C/m:=by rw [integral_const_mul,hint];ring
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFloorInvColumnSq432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFloorInvRowSq432
#print axioms Step17Source.Occupied.Marked.actualOldNativeTwoSidedSchurBilinear432
#print axioms Step17Source.Occupied.Marked.actualOldNativeUniformResolventIntegralPrice432
