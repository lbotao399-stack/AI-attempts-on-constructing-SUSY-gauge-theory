import XuGap.ActualNativeBandInvolution
import XuGap.ActualNativeBandOperatorMoments
import XuGap.ActualNativeHaarMatrix
import XuGap.ActualNativeHaarReality
namespace XuGap.ActualNativeBandSignHaar
noncomputable section
open scoped BigOperators
open UnitAddTorus
open XuGap.MagneticSpin947 XuGap.ActualNativeBandHaar
open XuGap.ActualNativeBandInvolution XuGap.ActualNativeBandCoefficient
open XuGap.ActualNativeBandKernel XuGap.ActualNativeBandOperatorMoments
open XuGap.ActualNativeHaarConvolution XuGap.ActualNativeHaarMatrix
open XuGap.ActualNativeHaarReality XuGap.ActualNativeHaarWeights
open XuGap.ActualNativeTorusLift XuGap.ActualNativeCenteredReduction
abbrev HTorus := ActualNativeTorusLift.Torus
abbrev HIndex := ActualNativeHaarWeights.Index

def chiralitySign (i:Fin 4):ℂ:=if i=0 ∨ i=3 then -1 else 1

theorem gamma5_entry (v:Spin) (i:Fin 4):gamma5 v i=chiralitySign i*v i:=by
  fin_cases i <;> simp [gamma5_explicit,chiralitySign]

def signHaar (k:ℕ) (i j:Fin 4):C(HTorus,ℂ):=
  chiralitySign i • ((2:ℂ) • haarEntry k i j-(if i=j then 1 else 0))

theorem signHaar_real (k:ℕ) (i j:Fin 4) (p:Fin 4→ℝ) (hp:∀ l,|p l|≤Real.pi):
    signHaar k i j (circleMap (fun l=>p l/(2*Real.pi)))=
      realBandSign k p (basisSpin j) i:=by
  unfold signHaar realBandSign
  simp only [ContinuousMap.smul_apply,ContinuousMap.sub_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,
    smul_eq_mul]
  rw [haarEntry_real k i j p hp,gamma5_entry]
  have he: (basisSpin j) i=(if i=j then 1 else 0):=by
    simp [basisSpin,EuclideanSpace.single_apply,eq_comm]
  simp only [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,he]
  by_cases h:i=j <;> simp [h]

theorem centered_torus_surjective (x:HTorus):∃ p:Fin 4→ℝ,
    (∀ l,|p l|≤Real.pi) ∧ circleMap (fun l=>p l/(2*Real.pi))=x:=by
  let u:=circleRep x
  let n:Fin 4→ℤ:=fun l=>centerIndex (2*Real.pi*u l)
  let p:Fin 4→ℝ:=fun l=>centerReal (2*Real.pi*u l)
  refine ⟨p,fun l=>centered_abs _,?_⟩
  have he:(fun l=>p l/(2*Real.pi))=fun l=>u l-(n l:ℝ):=by
    funext l
    dsimp [p,n,centerReal]
    field_simp [Real.pi_ne_zero]
    ring
  rw [he,←circleRep_right x]
  funext l
  change ((u l-(n l:ℝ):ℝ):UnitAddCircle)=(u l:UnitAddCircle)
  rw [QuotientAddGroup.eq,AddSubgroup.mem_zmultiples_iff]
  refine ⟨n l,?_⟩
  rw [zsmul_eq_mul,mul_one]
  ring

theorem Q_entry_coeff (k:ℕ) (i j:Fin 4) (n:HIndex):
    mFourierCoeff (signHaar k i j) n=
      chiralitySign i*(2*K k i j n-(if n=0 ∧ i=j then 1 else 0)):=by
  change coeffCLM n (signHaar k i j)=_
  unfold signHaar
  rw [map_smul,map_sub,map_smul]
  change chiralitySign i • ((2:ℂ) • K k i j n-coeffCLM n (if i=j then 1 else 0))=_
  by_cases h:i=j
  · simp only [h,if_true,and_true,smul_eq_mul,coeffCLM_apply]
    have h1:(⇑(1:C(HTorus,ℂ)))=(fun _:HTorus=>(1:ℂ)):=rfl
    rw [h1,coeff_one]
  · simp [h,smul_eq_mul,map_zero]

theorem Q_entry_summable (k:ℕ) (i j:Fin 4):
    Summable (fun n:HIndex=>‖mFourierCoeff (signHaar k i j) n‖):=by
  have hd:Summable (fun n:HIndex=>if n=0 then (1:ℝ) else 0):=by
    apply summable_of_ne_finset_zero (s:={0})
    intro n hn
    simp_all
  have hs:Summable (fun n:HIndex=>2*‖K k i j n‖+(if n=0 then 1 else 0)):=
    ((K_moments_summable k i j 0).1.mul_left 2).add hd
  apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun n=>?_) hs
  rw [Q_entry_coeff,norm_mul]
  have hsgn:‖chiralitySign i‖=1:=by unfold chiralitySign;split <;> simp
  rw [hsgn,one_mul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  norm_num
  by_cases hn:n=0 <;> by_cases hij:i=j <;> simp [hn,hij]

theorem signHaar_involution (k:ℕ) (i j:Fin 4):
    matrixMul (signHaar k) (signHaar k) i j=if i=j then 1 else 0:=by
  ext x
  obtain ⟨p,hp,rfl⟩:=centered_torus_surjective x
  unfold matrixMul
  simp only [ContinuousMap.sum_apply,ContinuousMap.mul_apply,signHaar_real k _ _ p hp]
  let Q:=realBandSign k p
  have h:Q*(Q)=1:=realBandSign_square k p
  have basis_expansion(v:Spin):v=∑ l:Fin 4,(v l) • basisSpin l:=by
    apply PiLp.ext
    intro a
    change v a=(EuclideanSpace.proj a) (∑ l:Fin 4,(v l) • basisSpin l)
    rw [map_sum]
    simp [basisSpin,map_smul,EuclideanSpace.single_apply,Finset.sum_ite_eq,eq_comm]
  have he:(Q (Q (basisSpin j))) i=∑ l:Fin 4,(Q (basisSpin l) i)*(Q (basisSpin j) l):=by
    nth_rw 1 [basis_expansion (Q (basisSpin j))]
    rw [map_sum]
    change (EuclideanSpace.proj i) (∑ l:Fin 4,Q ((Q (basisSpin j) l) • basisSpin l))=_
    simp only [map_sum,map_smul]
    change (∑ l:Fin 4,Q (basisSpin j) l*Q (basisSpin l) i)=_
    apply Finset.sum_congr rfl
    intro l hl
    exact mul_comm _ _
  rw [←he]
  change (Q*Q) (basisSpin j) i=_
  rw [h]
  by_cases hij:i=j <;> simp [hij,basisSpin,EuclideanSpace.single_apply,eq_comm]

theorem Q_entry_convolution (k:ℕ) (i j:Fin 4) (n:HIndex):
    HasSum (fun r:HIndex=>∑ l:Fin 4,mFourierCoeff (signHaar k i l) r*
      mFourierCoeff (signHaar k l j) (n-r)) (if n=0 ∧ i=j then 1 else 0):=
  matrix_involution_delta (signHaar k) (Q_entry_summable k) (signHaar_involution k) i j n

#print axioms XuGap.ActualNativeBandSignHaar.gamma5_entry
#print axioms XuGap.ActualNativeBandSignHaar.signHaar_real
#print axioms XuGap.ActualNativeBandSignHaar.centered_torus_surjective
#print axioms XuGap.ActualNativeBandSignHaar.Q_entry_coeff
#print axioms XuGap.ActualNativeBandSignHaar.Q_entry_summable
#print axioms XuGap.ActualNativeBandSignHaar.signHaar_involution
#print axioms XuGap.ActualNativeBandSignHaar.Q_entry_convolution
end
end XuGap.ActualNativeBandSignHaar
