import XuGap.ActualStationaryForceJets948
import Mathlib

/-! Exact analytic derivative of the same stationary force branch.
First equation is not an independent Taylor-coefficient assumption:
chain rule on force(t b,v(t))=0 gives the actual fine inverse source. -/
noncomputable section
namespace XuGap.ActualStationaryForceChain948
open Filter Topology Set
open XuGap.ActualStationaryForceJets948
variable {E B F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem derivative_of_zero (f:ℝ→F) (t:ℝ) (c:F)
    (h:HasDerivAt f c t) (hz:∀ᶠ s in 𝓝 t,f s=0):c=0 := by
  have h0 : HasDerivAt (fun _ :ℝ=>(0:F)) 0 t := hasDerivAt_const t 0
  have h' : HasDerivAt (fun _ :ℝ=>(0:F)) c t :=
    h.congr_of_eventuallyEq (hz.mono (fun s hs=>hs.symm))
  exact h'.unique h0

theorem force_path_derivative (force:B×E→F) (b:B) (v:ℝ→E) (t:ℝ) (v1:E)
    (A:(B×E)→L[ℝ]F)
    (hF:HasFDerivAt force A (t • b,v t)) (hv:HasDerivAt v v1 t)
    (hz:∀ᶠ s in 𝓝 t,force (s • b,v s)=0):A (b,v1)=0 := by
  have hb : HasDerivAt (fun s:ℝ=>s • b) b t:=by simpa using (hasDerivAt_id t).smul_const b
  have hp:HasDerivAt (fun s:ℝ=>(s • b,v s)) (b,v1) t:=hb.prodMk hv
  have hc : HasDerivAt (fun s:ℝ=>force (s • b,v s)) (A (b,v1)) t := hF.comp_hasDerivAt t hp
  exact derivative_of_zero _ _ _ hc hz

theorem original_first (force:B×E→F) (J:ForceJets (E:=E) (B:=B) (F:=F))
    (b:B) (v:ℝ→E) (v1:E) (A:(B×E)→L[ℝ]F)
    (hF:HasFDerivAt force A ((0:ℝ)•b,v 0)) (hv:HasDerivAt v v1 0)
    (hz:∀ᶠ s in 𝓝 (0:ℝ),force (s • b,v s)=0)
    (hA:∀ w z,A (w,z)=J.K z+J.coarse w) :
    v1=first J b := by
  have h:=force_path_derivative force b v 0 v1 A hF hv hz
  rw [hA] at h
  exact solve_linear J v1 _ h

end XuGap.ActualStationaryForceChain948
end

#print axioms XuGap.ActualStationaryForceChain948.derivative_of_zero
#print axioms XuGap.ActualStationaryForceChain948.force_path_derivative
#print axioms XuGap.ActualStationaryForceChain948.original_first
