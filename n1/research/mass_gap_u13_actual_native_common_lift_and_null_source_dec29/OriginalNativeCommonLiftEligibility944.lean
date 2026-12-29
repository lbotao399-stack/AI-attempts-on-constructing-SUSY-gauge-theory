import XuGap.OriginalNativeCommonLiftFrame944

namespace XuGap
open scoped BigOperators
open XuGap.ActualFiniteSU2OverlapU01 (SU2)
noncomputable section

def originalAxialRootFrame944 {ι:Type} (r:ι) (H:ι→SU2) (x:ι):SU2:=
  (H r)⁻¹*H x

theorem originalAxialRootFrameCov944 {ι:Type} (z r x:ι) (g H:ι→SU2):
    originalAxialRootFrame944 r (fun i=>g z*H i*(g i)⁻¹) x=
      originalFrameChange944 r g (originalAxialRootFrame944 r H) x:=by
  unfold originalAxialRootFrame944 originalFrameChange944
  group

def originalAxialEligibility944 {ι ε π:Type} [Fintype ε] [Fintype π]
    (src dst:ε→ι) (H:ι→SU2) (U:ε→SU2) (P:π→SU2) (C n:ℝ):Prop:=
  (∑ e,originalNativeChord944 (H (src e)*U e*(H (dst e))⁻¹))≤
    C*n*(∑ p,originalNativeChord944 (P p))

theorem originalAxialEligibilityCov944 {ι ε π:Type} [Fintype ε] [Fintype π]
    (z:ι) (src dst:ε→ι) (base:π→ι) (g H:ι→SU2) (U:ε→SU2) (P:π→SU2) (C n:ℝ):
    originalAxialEligibility944 src dst (fun i=>g z*H i*(g i)⁻¹)
      (fun e=>g (src e)*U e*(g (dst e))⁻¹)
      (fun p=>g (base p)*P p*(g (base p))⁻¹) C n↔
    originalAxialEligibility944 src dst H U P C n:=by
  unfold originalAxialEligibility944
  have h₁: (∑ e,originalNativeChord944
      ((g z*H (src e)*(g (src e))⁻¹)*(g (src e)*U e*(g (dst e))⁻¹)*
        (g z*H (dst e)*(g (dst e))⁻¹)⁻¹))=
      ∑ e,originalNativeChord944 (H (src e)*U e*(H (dst e))⁻¹):=by
    apply Finset.sum_congr rfl
    intro e _
    exact (congrArg originalNativeChord944 (originalFrameChangePair944 z (src e) (dst e) g H (U e))).trans
      (originalNativeChordConj944 (g z) _)
  rw [h₁]
  simp_rw [originalNativeChordConj944]

theorem originalCommonEligibleWeights944 {τ:Type} [Fintype τ]
    (goodA goodP:τ→Prop) [dA:DecidablePred goodA] [dP:DecidablePred goodP]
    (h:∀ t,goodA t↔goodP t) (t:τ):
    originalEligibleWeight944 (fun _ : Unit=>goodA) () t=
      originalEligibleWeight944 (fun _ : Unit=>goodP) () t:=by
  have e:goodA=goodP:=funext fun t=>propext (h t)
  subst goodP
  have hd:dA=dP:=Subsingleton.elim _ _
  cases hd
  rfl

/-- The original strict frame branch tests for every physical path
label are unchanged, not merely their averaged penalty. -/
theorem originalFrameTestsCov944 {ι τ:Type} (r:ι)
    (P:ι→ι→τ→SU2) (g h:ι→SU2) (δ:ℝ):
    (∀ i j t,originalNativeChord944 (originalFrameChange944 r g h i*
      (g i*P i j t*(g j)⁻¹)*(originalFrameChange944 r g h j)⁻¹)<δ) ↔
    (∀ i j t,originalNativeChord944 (h i*P i j t*(h j)⁻¹)<δ):=by
  simp only [originalFrameChangePair944,originalNativeChordConj944]

#print axioms originalAxialRootFrameCov944
#print axioms originalAxialEligibilityCov944
#print axioms originalCommonEligibleWeights944
#print axioms originalFrameTestsCov944
end
end XuGap
