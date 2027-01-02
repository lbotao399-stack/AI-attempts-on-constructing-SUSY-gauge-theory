import OriginalActualFullIncidentNativeCombined432
import Mathlib.LinearAlgebra.Matrix.Block
namespace Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.MagneticGrid
open Matrix MeasureTheory
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 1000000
variable {I C:Type}[Fintype I][DecidableEq I][Fintype C][DecidableEq C]
theorem actualComplexPartitionExact (Q:Matrix I I ℝ)(hQ:Q.PosDef)(b:ℂ)(hb:0<b.re):
    originalComplexPartition944 Q b=
    ((Real.sqrt Q.det)⁻¹:ℝ) *
      (((Real.pi:ℂ)/(b/2))^(1/2:ℂ))^(Fintype.card I):=by
  obtain ⟨M,u,hM,hq,_⟩:=originalWhitenTilt944 Q 0 hQ isHermitian_zero
  have hquad:∀z,originalRealQuadratic944 Q (M.toLin' z)=∑i,(z i)^2:=by
    intro z
    rw [originalRealQuadraticCongr944,hq,←diagonal_one,originalRealQuadraticDiagonal944]
    simp
  let f:=fun z:I→ℝ=>Complex.exp (-b*(originalRealQuadratic944 Q z:ℂ)/2)
  have hf:StronglyMeasurable f:=by
    have hm:Measurable f:=by
      unfold f originalRealQuadratic944
      fun_prop
    exact hm.stronglyMeasurable
  have hform:∀z,f (M.toLin' z)=Complex.exp (∑i,-(b/2)*(z i:ℂ)^2):=by
    intro z
    change Complex.exp (-b*(originalRealQuadratic944 Q (M.toLin' z):ℂ)/2)=_
    rw [hquad]
    push_cast
    congr 1
    rw [Finset.mul_sum,Finset.sum_div]
    exact Finset.sum_congr rfl (fun i _=>by ring)
  have hi:=originalCommonComplexChange944 M hM f hf
  simp_rw [hform] at hi
  rw [originalComplexDiagonal944 b hb,Finset.prod_const,Finset.card_univ] at hi
  have hd:=congrArg Matrix.det hq
  simp only [Matrix.det_mul,Matrix.det_one] at hd
  have hstar:(star M).det=M.det:=by
    change (Mᴴ).det=M.det
    rw [Matrix.det_conjTranspose]
    simp
  rw [hstar] at hd
  have hdet:Q.det=(M.det⁻¹)^2:=by
    field_simp [hM]
    nlinarith [hd]
  have hroot:Real.sqrt Q.det=|M.det⁻¹|:=by rw [hdet,Real.sqrt_sq_eq_abs]
  have hroot0:(Real.sqrt Q.det:ℂ)≠0:=by
    exact_mod_cast (Real.sqrt_pos.2 hQ.det_pos).ne'
  rw [←hroot] at hi
  change (((Real.pi:ℂ)/(b/2))^(1/2:ℂ))^(Fintype.card I)=
    (Real.sqrt Q.det:ℂ)*originalComplexPartition944 Q b at hi
  rw [hi]
  push_cast
  field_simp [hroot0]

theorem actualComplexPartitionFiberProduct (p:I→C)(Q:Matrix I I ℝ)
    (hQ:Q.PosDef)(hcross:∀i j,p i≠p j→Q i j=0)(b:ℂ)(hb:0<b.re):
    originalComplexPartition944 Q b=
      ∏c:C,originalComplexPartition944 (Q.toSquareBlock p c) b:=by
  classical
  letI:LinearOrder C:=LinearOrder.lift' (Fintype.equivFin C) (Fintype.equivFin C).injective
  have hBlock:∀c,(Q.toSquareBlock p c).PosDef:=fun c=>
    hQ.submatrix Subtype.val_injective
  have ht:Q.BlockTriangular p:=fun _ _ h=>hcross _ _ (ne_of_gt h)
  have hd:=ht.det_fintype
  have hroot:Real.sqrt Q.det=∏c:C,Real.sqrt ((Q.toSquareBlock p c).det):=by
    rw [hd,Real.sqrt_prod _ (fun c _=>(hBlock c).det_pos.le)]
  have hcard:Fintype.card I=∑c:C,Fintype.card {i:I // p i=c}:=by
    rw [←Fintype.card_sigma]
    exact (Fintype.card_congr (Equiv.sigmaFiberEquiv p)).symm
  rw [actualComplexPartitionExact Q hQ b hb,hroot,hcard]
  simp_rw [actualComplexPartitionExact _ (hBlock _) b hb]
  push_cast
  rw [Finset.prod_mul_distrib,Finset.prod_inv_distrib,Finset.prod_pow_eq_pow_sum]


end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualComplexPartitionExact
#print axioms Step17Source.Occupied.HardTwo.actualComplexPartitionFiberProduct
