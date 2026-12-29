import XuGap.OriginalRNUnitaryJointContinuous851
import XuGap.OriginalRNActualMultiplierRep851
import XuGap.TranslationUnitary
namespace XuGap
noncomputable section
open Set Filter Topology
variable {H K:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  (B:ℕ→H→L[ℂ]H) (R:closure (range B)→K→L[ℂ]K)
  (hMul:∀ x y:closure (range B),(x:H→L[ℂ]H)*(y:H→L[ℂ]H)∈closure (range B))
  (hP:∀ x y:closure (range B),R ⟨(x:H→L[ℂ]H)*(y:H→L[ℂ]H),hMul x y⟩=R x*R y)

include hMul hP in
theorem originalRNReadProductEq851 {a b c d:H→L[ℂ]H} {a' b' c' d':K→L[ℂ]K}
    (ha:OriginalRNReadEq851 B R a a') (hb:OriginalRNReadEq851 B R b b')
    (hc:OriginalRNReadEq851 B R c c') (hd:OriginalRNReadEq851 B R d d')
    (h:a*b=c*d):a'*b'=c'*d':=by
  have h1:=originalRNReadEq_mul851 B R hMul hP ha hb
  have h2:=originalRNReadEq_mul851 B R hMul hP hc hd
  rw [h] at h1
  obtain ⟨h1,h1'⟩:=h1
  obtain ⟨h2,h2'⟩:=h2
  exact h1'.symm.trans h2'

variable {L:Type} [TopologicalSpace L] (t:Momentum→K≃ₗᵢ[ℂ]K)
  (ht:∀ v:K,Continuous (fun x=>t x v))
  (W:L→K≃ₗᵢ[ℂ]K) (hW:∀ v:K,Continuous (fun g=>W g v))
  (P:L→Momentum→Momentum) (hPcont:Continuous (fun z:L×Momentum=>P z.1 z.2))
  (D:Set L) (hDense:Dense D) (Q:Set Momentum) (hDenseQ:Dense Q)

include ht hW hPcont hDense hDenseQ in
theorem originalRNSelectedPoincareCovAll851
    (hCov:∀ g∈D,∀ x∈Q,∀ v:K,t (P g x) (W g v)=W g (t x v)):
    ∀ g x v,t (P g x) (W g v)=W g (t x v):=by
  have hTjoint:=originalRNUnitaryJointContinuous851 t ht
  have hWjoint:=originalRNUnitaryJointContinuous851 W hW
  have h1 (g:L) (v:K):Continuous (fun x:Momentum=>t (P g x) (W g v)):=by
    have hp:Continuous (fun x:Momentum=>P g x):=hPcont.comp (continuous_const.prodMk continuous_id)
    exact hTjoint.comp (hp.prodMk (continuous_const : Continuous (fun _ : Momentum=>W g v)))
  have h2 (g:L) (v:K):Continuous (fun x:Momentum=>W g (t x v)):=
    (W g).continuous.comp (ht v)
  have hQ (g:L) (hg:g∈D) (x:Momentum) (v:K):t (P g x) (W g v)=W g (t x v):=by
    have hC:IsClosed {x:Momentum|t (P g x) (W g v)=W g (t x v)}:=isClosed_eq (h1 g v) (h2 g v)
    exact closure_minimal (fun _ hx=>hCov g hg _ hx v) hC (hDenseQ x)
  intro g x v
  have hp:Continuous (fun g:L=>P g x):=hPcont.comp (continuous_id.prodMk continuous_const)
  have h3:Continuous (fun g:L=>t (P g x) (W g v)):=hTjoint.comp (hp.prodMk (hW v))
  have h4:Continuous (fun g:L=>W g (t x v)):=hW (t x v)
  have hC:IsClosed {g:L|t (P g x) (W g v)=W g (t x v)}:=isClosed_eq h3 h4
  exact closure_minimal (fun a ha=>hQ a ha x v) hC (hDense g)

#print axioms originalRNReadProductEq851
#print axioms originalRNSelectedPoincareCovAll851
end
end XuGap
