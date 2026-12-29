import XuGap.OriginalRNPhysicalSelectedCharge851
import XuGap.ActualCommonRNSuperalgebra
namespace XuGap
noncomputable section
open Set
open scoped CompactlySupported InnerProductSpace
variable {H K:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
 (S:JointSpectrum H)
variable {D:ℕ→H→L[ℂ]H} {v:ℕ→K} {r:ℕ→ℕ→ℕ}
 {hMem:∀ f:C_c(FourMomentum,ℝ),S.read (actualCompactRealSymbol f)∈closure (range D)}
 (C:ActualRNClosureSpectrum S D v r hMem)
 (hBand:∀ k,OriginalRNReadEq851 D C.R (S.resolution.band k) (C.spectrum.resolution.band k))
 (Q B:Fin 2→ActualRNDiagonalRegister S.resolution)
 (hQ:∀ i k,(Q i).col k∈closure (range D))
 (hB:∀ i k,(B i).col k∈closure (range D))
 (hLaw:ActualRNChargeBandLaws (actualRNMomentumRegister S) Q B)
local notation "q" => (fun i=>originalRNPhysicalSelectedCharge851 S C hBand (Q i) (hQ i))
local notation "b" => (fun i=>originalRNPhysicalSelectedCharge851 S C hBand (B i) (hB i))
local notation "P" => actualRNMomentumRegister S
local notation "p" => actualRNMomentumRegister C.spectrum
local notation "mulR" => originalRNReadEq_mul851 D C.R C.mulClosed C.mulLaw
local notation "addR" => originalRNReadEq_add851 D C.R C.addClosed C.addLaw
local notation "starR" => originalRNReadEq_star851 D C.R C.starClosed C.starLaw
local notation "smulR" => originalRNReadEq_smul851 D C.R C.smulClosed C.smulLaw
local notation "subR" => originalRNReadEq_sub851 D C.R C.addClosed C.smulClosed C.addLaw C.smulLaw
local notation "zeroR" => originalRNReadEq_zero851 D C.R C.smulClosed C.smulLaw
local notation "qR" => (fun i k=>originalRNPhysicalSelectedCharge_read851 S C hBand (Q i) (hQ i) k)
local notation "bR" => (fun i k=>originalRNPhysicalSelectedCharge_read851 S C hBand (B i) (hB i) k)
local notation "pR" => (fun i k=>originalRNPhysicalMomentumRead851 S C hBand i k)
theorem originalRNPhysicalReadSame851 (a:H→L[ℂ]H) (x y:K→L[ℂ]K)
 (hx:OriginalRNReadEq851 D C.R a x) (hy:OriginalRNReadEq851 D C.R a y):x=y:=by
  obtain ⟨_,hx⟩:=hx
  obtain ⟨_,hy⟩:=hy
  exact hx.symm.trans hy

include hBand in
theorem originalRNPhysicalSelectedBispinorRead851 (i j:Fin 2)(k:ℕ):
    OriginalRNReadEq851 D C.R (actualRNChargeBispinorCol P i j k) (actualRNChargeBispinorCol p i j k):=by
  unfold actualRNChargeBispinorCol
  split_ifs
  · exact addR (pR 0 k) (pR 3 k)
  · exact subR (pR 0 k) (pR 3 k)
  · exact subR (pR 1 k) (smulR (pR 2 k) Complex.I)
  · exact addR (pR 1 k) (smulR (pR 2 k) Complex.I)

include hLaw in
theorem originalRNPhysicalSelectedBandLaws851:ActualRNChargeBandLaws p q b where
  adj i j k u v:=by
    have he:star ((Q i).col j*S.resolution.band j)*S.resolution.band k=
        star (S.resolution.band j)*((B i).col k*S.resolution.band k):=by
      ext z
      apply ext_inner_left ℂ
      intro x
      simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
      exact hLaw.adj i j k x z
    have h1:=mulR (starR (mulR (qR i j) (hBand j))) (hBand k)
    have h2:=mulR (starR (hBand j)) (mulR (bR i k) (hBand k))
    rw [he] at h1
    have hEq:=originalRNPhysicalReadSame851 S C _ _ _ h1 h2
    have h:=congrArg (fun E:K→L[ℂ]K=>⟪u,E v⟫_ℂ) hEq
    simpa only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right] using h
  mixed i j k v:=by
    have he:((Q i).col k*(B j).col k+(B j).col k*(Q i).col k)*S.resolution.band k=
      ((2:ℂ)•actualRNChargeBispinorCol P i j k)*S.resolution.band k:=by
      ext z
      exact hLaw.mixed i j k z
    have h1:=mulR (addR (mulR (qR i k) (bR j k)) (mulR (bR j k) (qR i k))) (hBand k)
    have h2:=mulR (smulR (originalRNPhysicalSelectedBispinorRead851 S C hBand i j k) 2) (hBand k)
    rw [he] at h1
    exact congrArg (fun E:K→L[ℂ]K=>E v) (originalRNPhysicalReadSame851 S C _ _ _ h1 h2)
  qq i j k v:=by
    have he:((Q i).col k*(Q j).col k+(Q j).col k*(Q i).col k)*S.resolution.band k=0:=by
      ext z
      exact hLaw.qq i j k z
    have h1:=mulR (addR (mulR (qR i k) (qR j k)) (mulR (qR j k) (qR i k))) (hBand k)
    rw [he] at h1
    exact congrArg (fun E:K→L[ℂ]K=>E v) (originalRNPhysicalReadSame851 S C _ _ _ h1 zeroR)
  bb i j k v:=by
    have he:((B i).col k*(B j).col k+(B j).col k*(B i).col k)*S.resolution.band k=0:=by
      ext z
      exact hLaw.bb i j k z
    have h1:=mulR (addR (mulR (bR i k) (bR j k)) (mulR (bR j k) (bR i k))) (hBand k)
    rw [he] at h1
    exact congrArg (fun E:K→L[ℂ]K=>E v) (originalRNPhysicalReadSame851 S C _ _ _ h1 zeroR)
  commQ μ i k v:=by
    have he:((P μ).col k*(Q i).col k)*S.resolution.band k=
      ((Q i).col k*(P μ).col k)*S.resolution.band k:=by
      ext z
      exact hLaw.commQ μ i k z
    have h1:=mulR (mulR (pR μ k) (qR i k)) (hBand k)
    have h2:=mulR (mulR (qR i k) (pR μ k)) (hBand k)
    change actualRNMomentumCol S μ k*(Q i).col k*S.resolution.band k=(Q i).col k*actualRNMomentumCol S μ k*S.resolution.band k at he
    rw [he] at h1
    exact congrArg (fun E:K→L[ℂ]K=>E v) (originalRNPhysicalReadSame851 S C _ _ _ h1 h2)
  commB μ i k v:=by
    have he:((P μ).col k*(B i).col k)*S.resolution.band k=
      ((B i).col k*(P μ).col k)*S.resolution.band k:=by
      ext z
      exact hLaw.commB μ i k z
    have h1:=mulR (mulR (pR μ k) (bR i k)) (hBand k)
    have h2:=mulR (mulR (bR i k) (pR μ k)) (hBand k)
    change actualRNMomentumCol S μ k*(B i).col k*S.resolution.band k=(B i).col k*actualRNMomentumCol S μ k*S.resolution.band k at he
    rw [he] at h1
    exact congrArg (fun E:K→L[ℂ]K=>E v) (originalRNPhysicalReadSame851 S C _ _ _ h1 h2)
#print axioms originalRNPhysicalSelectedBispinorRead851
#print axioms originalRNPhysicalSelectedBandLaws851
end
end XuGap
