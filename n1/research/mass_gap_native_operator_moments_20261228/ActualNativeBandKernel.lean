import XuGap.ActualNativeBandCoefficient
namespace XuGap.ActualNativeBandKernel
noncomputable section
open scoped BigOperators InnerProductSpace
open XuGap.MagneticSpin947 XuGap.ActualNativeBandHaar XuGap.ActualNativeBandCoefficient
open XuGap.ActualNativeHaarWeights XuGap.ActualNativeGlobalBand XuGap.ActualNativeGlobalOperator
open XuGap.NativeSmoothBandSpin947

def rankUnit (i j:Fin 4):Spin→L[ℂ]Spin:=
  (EuclideanSpace.proj j:Spin→L[ℂ]ℂ).smulRight (basisSpin i)

theorem basisSpin_norm (j:Fin 4):‖basisSpin j‖=1:=by simp [basisSpin,EuclideanSpace.norm_single]

theorem rankUnit_norm (i j:Fin 4):‖rankUnit i j‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  unfold rankUnit
  rw [ContinuousLinearMap.smulRight_apply,norm_smul,basisSpin_norm,mul_one,one_mul]
  change ‖v j‖≤‖v‖
  have h:⟪basisSpin j,v⟫_ℂ=v j:=by simp [basisSpin,EuclideanSpace.inner_single_left]
  rw [←h]
  simpa [basisSpin_norm] using norm_inner_le_norm (basisSpin j) v

theorem rankUnit_basis (i j l:Fin 4):rankUnit i j (basisSpin l)=if j=l then basisSpin i else 0:=by
  unfold rankUnit
  rw [ContinuousLinearMap.smulRight_apply]
  change (basisSpin l j) • basisSpin i=_
  rw [basisSpin,EuclideanSpace.single_apply]
  split <;> simp_all

def KOp (k:ℕ) (n:Index):Spin→L[ℂ]Spin:=
  ∑ i:Fin 4,∑ j:Fin 4,K k i j n • rankUnit i j

theorem KOp_basis_entry (k:ℕ) (n:Index) (i j:Fin 4):
    KOp k n (basisSpin j) i=K k i j n:=by
  unfold KOp
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply]
  simp_rw [rankUnit_basis]
  -- evaluation is the actual Euclidean coordinate linear map
  change (EuclideanSpace.proj i) (∑ i':Fin 4, ∑ j':Fin 4,
    K k i' j' n • (if j'=j then basisSpin i' else 0))=_
  simp only [map_sum,map_smul]
  have he (a b:Fin 4):
      (if b=j then basisSpin a else 0) i=if b=j then (if a=i then (1:ℂ) else 0) else 0:=by
    by_cases hb:b=j <;> simp [hb,basisSpin,EuclideanSpace.single_apply,eq_comm]
  change (∑ a:Fin 4,∑ b:Fin 4,K k a b n * (if b=j then basisSpin a else 0) i)=_
  simp_rw [he]
  simp [mul_ite,Finset.sum_ite_eq,Finset.sum_ite_eq']

set_option maxHeartbeats 800000 in
theorem KOp_norm (k:ℕ) (n:Index):‖KOp k n‖≤∑ i:Fin 4,∑ j:Fin 4,‖K k i j n‖:=by
  unfold KOp
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _=>?_) )
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _=>?_) )
  calc
    ‖K k i j n • rankUnit i j‖≤‖K k i j n‖*‖rankUnit i j‖:=
      norm_smul_le (K k i j n) (rankUnit i j)
    _≤_:= (mul_le_mul_of_nonneg_left (rankUnit_norm i j) (norm_nonneg (K k i j n))).trans_eq (mul_one _)

theorem KOp_weighted_summable (k:ℕ) (m:ℕ):
    Summable (fun n:Index=>(1+indexLength n)^m*Real.exp ((globalWidth/4)*indexLength n)*‖KOp k n‖):=by
  let w(n:Index):ℝ:=(1+indexLength n)^m*Real.exp ((globalWidth/4)*indexLength n)
  have hw(n:Index):0≤w n:=by
    have h:0≤ indexLength n:=Finset.sum_nonneg (fun _ _=>abs_nonneg _)
    unfold w;positivity
  have hh:Summable (fun n:Index=>∑ i:Fin 4,∑ j:Fin 4,w n*‖K k i j n‖):=
    summable_sum (fun i _=>summable_sum (fun j _=>K_summable_weight k i j m))
  apply Summable.of_nonneg_of_le (fun n=>mul_nonneg (hw n) (norm_nonneg _)) (fun n=>?_) hh
  simp_rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (KOp_norm k n) (hw n)

/-- One constant for every original odd band width. -/
theorem KOp_weighted_uniform (k m:ℕ):
    (∑' n:Index,(1+indexLength n)^m*Real.exp ((globalWidth/4)*indexLength n)*‖KOp k n‖)≤
      16*globalBound*(∑' z:ActualMagneticStripMoments.Displacement,
        (1+ActualMagneticStripMoments.length z)^m*Real.exp (-(globalWidth/2-globalWidth/4)*ActualMagneticStripMoments.length z)):=by
  let w(n:Index):ℝ:=(1+indexLength n)^m*Real.exp ((globalWidth/4)*indexLength n)
  have hw(n:Index):0≤w n:=by
    have hn:0≤ indexLength n:=Finset.sum_nonneg (fun _ _=>abs_nonneg _)
    unfold w; positivity
  have hs (i j:Fin 4):Summable (fun n:Index=>w n*‖K k i j n‖):=K_summable_weight k i j m
  have hh:Summable (fun n:Index=>∑ i:Fin 4,∑ j:Fin 4,w n*‖K k i j n‖):=
    summable_sum (fun i _=>summable_sum (fun j _=>hs i j))
  calc
    _≤∑' n:Index,∑ i:Fin 4,∑ j:Fin 4,w n*‖K k i j n‖:=
      (KOp_weighted_summable k m).tsum_le_tsum (fun n=>by
        simp_rw [←Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (KOp_norm k n) (hw n)) hh
    _=∑ i:Fin 4,∑ j:Fin 4,∑' n:Index,w n*‖K k i j n‖:=by
      rw [Summable.tsum_finsetSum (fun i _=>summable_sum (fun j _=>hs i j))]
      apply Finset.sum_congr rfl
      intro i hi
      exact Summable.tsum_finsetSum (fun j _=>hs i j)
    _≤_:=by
      calc
        _≤∑ i:Fin 4,∑ j:Fin 4,globalBound*(∑' z:ActualMagneticStripMoments.Displacement,
          (1+ActualMagneticStripMoments.length z)^m*Real.exp (-(globalWidth/2-globalWidth/4)*ActualMagneticStripMoments.length z)):=
          Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>
            actual_weighted_Haar_bound (haarEntry k i j) (globalWidth/4) (globalWidth/2)
              globalBound (by linarith [globalWidth_pos]) (by simpa [indexLength] using haarEntry_decay k i j) m
        _=_:=by simp; ring

#print axioms XuGap.ActualNativeBandKernel.KOp_weighted_uniform
#print axioms XuGap.ActualNativeBandKernel.basisSpin_norm
#print axioms XuGap.ActualNativeBandKernel.rankUnit_norm
#print axioms XuGap.ActualNativeBandKernel.rankUnit_basis
#print axioms XuGap.ActualNativeBandKernel.KOp_basis_entry
#print axioms XuGap.ActualNativeBandKernel.KOp_norm
#print axioms XuGap.ActualNativeBandKernel.KOp_weighted_summable
end
end XuGap.ActualNativeBandKernel
