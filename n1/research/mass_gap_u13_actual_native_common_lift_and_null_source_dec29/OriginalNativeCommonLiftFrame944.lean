import XuGap.OriginalNativeBondCovariance944
import XuGap.OriginalNativeEligibleTags944

/-! Original November §7.1 actual finite nonlinear frame and predictor
branch comparison on a common nonwinding lift. The local lifted path
labels and their weights remain identical; only endpoint frames change. -/
namespace XuGap
open scoped BigOperators
open XuGap.ActualFiniteSU2OverlapU01 (SU2)
noncomputable section

def originalNativeChord944 (u:SU2):ℝ:=Real.sqrt (2*originalNativeBondPrice944 u)

theorem originalNativeChordConj944 (a u:SU2):
    originalNativeChord944 (a*u*a⁻¹)=originalNativeChord944 u:=by
  unfold originalNativeChord944
  rw [originalNativeBondPriceConj944]

def originalFrameChange944 {ι:Type} (r:ι) (g h:ι→SU2) (i:ι):SU2:=
  g r*h i*(g i)⁻¹

theorem originalFrameChangeRoot944 {ι:Type} (r:ι) (g h:ι→SU2) (hr:h r=1):
    originalFrameChange944 r g h r=1:=by
  unfold originalFrameChange944
  rw [hr,mul_one,mul_inv_cancel]

theorem originalFrameChangePair944 {ι:Type} (r i j:ι) (g h:ι→SU2) (P:SU2):
    originalFrameChange944 r g h i*(g i*P*(g j)⁻¹)*(originalFrameChange944 r g h j)⁻¹ =
      g r*(h i*P*(h j)⁻¹)*(g r)⁻¹:=by
  unfold originalFrameChange944
  group

theorem originalFrameChangeInverse944 {ι:Type} (r:ι) (g h:ι→SU2):
    originalFrameChange944 r (fun i=>(g i)⁻¹) (originalFrameChange944 r g h)=h:=by
  funext i
  unfold originalFrameChange944
  group

def originalFrameFunctional944 {ι τ:Type} [Fintype ι] [Fintype τ]
    (w:ι→ι→τ→ℝ) (P:ι→ι→τ→SU2) (h:ι→SU2):ℝ:=
  ∑ i,∑ j,∑ t,w i j t*originalNativeBondPrice944 (h i*P i j t*(h j)⁻¹)

theorem originalFrameFunctionalCov944 {ι τ:Type} [Fintype ι] [Fintype τ]
    (r:ι) (w:ι→ι→τ→ℝ) (P:ι→ι→τ→SU2) (g h:ι→SU2):
    originalFrameFunctional944 w (fun i j t=>g i*P i j t*(g j)⁻¹)
      (originalFrameChange944 r g h)=originalFrameFunctional944 w P h:=by
  unfold originalFrameFunctional944
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro t _
  rw [originalFrameChangePair944,originalNativeBondPriceConj944]

theorem originalFrameMinimumCov944 {ι τ:Type} [Fintype ι] [Fintype τ]
    (r:ι) (w:ι→ι→τ→ℝ) (P:ι→ι→τ→SU2) (g h:ι→SU2) (hr:h r=1)
    (hmin:∀ k:ι→SU2,k r=1→ originalFrameFunctional944 w P h≤originalFrameFunctional944 w P k)
    (huniq:∀ k:ι→SU2,k r=1→ originalFrameFunctional944 w P k=originalFrameFunctional944 w P h→k=h):
    let P':=fun i j t=>g i*P i j t*(g j)⁻¹
    let h':=originalFrameChange944 r g h
    h' r=1 ∧
    (∀ k:ι→SU2,k r=1→ originalFrameFunctional944 w P' h'≤originalFrameFunctional944 w P' k) ∧
    (∀ k:ι→SU2,k r=1→ originalFrameFunctional944 w P' k=originalFrameFunctional944 w P' h'→k=h'):=by
  dsimp only
  refine ⟨originalFrameChangeRoot944 r g h hr,?_,?_⟩
  · intro k hk
    let a:=originalFrameChange944 r (fun i=>(g i)⁻¹) k
    have ha:a r=1:=originalFrameChangeRoot944 r _ _ hk
    have hcov:originalFrameFunctional944 w (fun i j t=>g i*P i j t*(g j)⁻¹) k=
        originalFrameFunctional944 w P a:=by
      have hh:=originalFrameFunctionalCov944 r w P g a
      have ea:originalFrameChange944 r g a=k:=by
        simpa [a] using originalFrameChangeInverse944 r (fun i=>(g i)⁻¹) k
      rw [ea] at hh
      exact hh
    rw [originalFrameFunctionalCov944,hcov]
    exact hmin a ha
  · intro k hk he
    let a:=originalFrameChange944 r (fun i=>(g i)⁻¹) k
    have ha:a r=1:=originalFrameChangeRoot944 r _ _ hk
    have ea:originalFrameChange944 r g a=k:=by
      simpa [a] using originalFrameChangeInverse944 r (fun i=>(g i)⁻¹) k
    have hc:=originalFrameFunctionalCov944 r w P g a
    rw [ea,he,originalFrameFunctionalCov944] at hc
    rw [←ea,huniq a ha hc.symm]

#print axioms originalFrameChangePair944
#print axioms originalFrameFunctionalCov944
#print axioms originalFrameMinimumCov944
end
end XuGap
