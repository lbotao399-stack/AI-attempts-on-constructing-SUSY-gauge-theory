import OriginalActualPrincipalGramSpectral851
import Mathlib.Analysis.Real.Sqrt
/-! Finite same-window shifted resolvent entry price from the
actual positive floor. No uniform infinite-volume limit is used;
all finite matrix entries are the same two principal compressions. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix
open scoped BigOperators
variable {I:Type}[Fintype I][DecidableEq I]
theorem actualOldNativePositiveFloorPosDef432(A:Matrix I I ℝ)(m:ℝ)(hm:0<m)
    (hFloor:(A-m•(1:Matrix I I ℝ)).PosSemidef):A.PosDef:=by
  have h:((m•(1:Matrix I I ℝ))+(A-m•(1:Matrix I I ℝ))).PosDef:=
    (Matrix.PosDef.one.smul hm).add_posSemidef hFloor
  convert h using 1 <;> abel

theorem actualOldNativePositiveFloorInvEntry432(A:Matrix I I ℝ)(m:ℝ)(hm:0<m)
    (hFloor:(A-m•(1:Matrix I I ℝ)).PosSemidef)(i j:I):
    |A⁻¹ i j|≤1/m:=by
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
  have hs:star v ⬝ᵥ v=S:=by
    simp [dotProduct,S,Pi.star_apply,pow_two]
  have he:=hFloor.dotProduct_mulVec_nonneg v
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_sub,dotProduct_smul,hd,hs] at he
  have hms:m*S≤v j:=by simpa [smul_eq_mul,sub_nonneg] using he
  have hS:0≤S:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hpart:∀k:I,(v k)^2≤S:=fun k=>Finset.single_le_sum (fun _ _=>sq_nonneg _) (Finset.mem_univ k)
  have hj:v j≤Real.sqrt S:=Real.le_sqrt_of_sq_le (hpart j)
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
  exact (Real.abs_le_sqrt (hpart i)).trans hroot

theorem actualOldNativeShiftedFloor432(A:Matrix I I ℝ)(m u:ℝ)
    (hFloor:(A-m•(1:Matrix I I ℝ)).PosSemidef):
    ((A+u•(1:Matrix I I ℝ))-(m+u)•(1:Matrix I I ℝ)).PosSemidef:=by
  convert hFloor using 1 <;> module

theorem actualOldNativeShiftedResolventDiffEntry432(A B:Matrix I I ℝ)(m u:ℝ)(hm:0<m)(hu:0≤u)
    (hA:(A-m•(1:Matrix I I ℝ)).PosSemidef)(hB:(B-m•(1:Matrix I I ℝ)).PosSemidef)(i j:I):
    |((A+u•(1:Matrix I I ℝ))⁻¹-(B+u•(1:Matrix I I ℝ))⁻¹) i j|≤
      (∑k:I,∑l:I,|(B-A) k l|)/(m+u)^2:=by
  classical
  let C:=A+u•(1:Matrix I I ℝ)
  let D:=B+u•(1:Matrix I I ℝ)
  let μ:=m+u
  have hμ:0<μ:=by dsimp [μ];linarith
  have hC:=actualOldNativeShiftedFloor432 A m u hA
  have hD:=actualOldNativeShiftedFloor432 B m u hB
  have hCp:=actualOldNativePositiveFloorPosDef432 C μ hμ hC
  have hDp:=actualOldNativePositiveFloorPosDef432 D μ hμ hD
  have hCi:C⁻¹*C=1:=Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hCp.isUnit)
  have hDi:D*D⁻¹=1:=Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hDp.isUnit)
  have he:C⁻¹-D⁻¹=C⁻¹*(B-A)*D⁻¹:=by
    have hdiff:B-A=D-C:=by dsimp [C,D];abel
    rw [hdiff,mul_sub,sub_mul,mul_assoc C⁻¹ D D⁻¹,hDi,mul_one,hCi,one_mul]
  change |(C⁻¹-D⁻¹) i j|≤_
  rw [he,Matrix.mul_apply]
  calc
    _≤∑l:I,|(C⁻¹*(B-A)) i l * D⁻¹ l j| :=Finset.abs_sum_le_sum_abs _ _
    _≤∑l:I,∑k:I,|(B-A) k l|/μ^2:=by
      apply Finset.sum_le_sum
      intro l _
      rw [abs_mul,Matrix.mul_apply]
      have hsum:=Finset.abs_sum_le_sum_abs (fun k:I=>C⁻¹ i k*(B-A) k l) Finset.univ
      calc
        _≤(∑k:I,|C⁻¹ i k*(B-A) k l|)*|D⁻¹ l j| :=
          mul_le_mul_of_nonneg_right hsum (abs_nonneg _)
        _=∑k:I,|C⁻¹ i k| * |(B-A) k l| * |D⁻¹ l j| :=by simp [Finset.sum_mul,abs_mul]
        _≤∑k:I,|(B-A) k l|/μ^2:=by
          apply Finset.sum_le_sum
          intro k _
          have hc:=actualOldNativePositiveFloorInvEntry432 C μ hμ hC i k
          have hd:=actualOldNativePositiveFloorInvEntry432 D μ hμ hD l j
          have h1:=mul_le_mul_of_nonneg_right hc (abs_nonneg ((B-A) k l))
          have h2:=mul_le_mul h1 hd (abs_nonneg _) (by positivity :0≤(1/μ)*|(B-A) k l|)
          exact h2.trans_eq (by field_simp [hμ.ne'] <;> ring)
    _=_:=by
      rw [Finset.sum_comm]
      simp_rw [←Finset.sum_div]
      rfl
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativePositiveFloorPosDef432
#print axioms Step17Source.Occupied.Marked.actualOldNativePositiveFloorInvEntry432
#print axioms Step17Source.Occupied.Marked.actualOldNativeShiftedFloor432
#print axioms Step17Source.Occupied.Marked.actualOldNativeShiftedResolventDiffEntry432
