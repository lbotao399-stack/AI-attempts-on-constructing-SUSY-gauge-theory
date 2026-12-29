import XuGap.ActualStationaryActualSitePathChart944
import XuGap.ActualStationarySiteBranchComplete944

/-! Actual original fallback axial H^t_x is the literal route from
the chosen root of the same retained alternative t. The frame root
normalization and full branch equality consume those exact paths,
without second independent candidate frames. -/
namespace XuGap.ActualStationaryActualAxialPathChart944
open XuGap
open XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Config SU2)
open XuGap.ActualMagneticSignedPaths (Step)
open XuGap.ActualStationaryFundamentalPath944
open XuGap.ActualStationaryFundamentalLocalChart944
open XuGap.ActualStationaryFundamentalForwardChart944
noncomputable section
variable {n m:ℕ} [NeZero n] [NeZero m]
variable {ι κ τ σ:Type}

def axialSource (A:Config n) (f:ι→FlatSite n) (a:τ→ι)
    (route:τ→ι→List Step) (t:τ) (i:ι):SU2:=
  fundamentalPath A (f (a t)) (route t i)

def axialTarget (A:Config n) (f:ι→FlatSite n) (a:τ→ι)
    (route:τ→ι→List Step) (e:ι≃κ) (d:τ≃σ) (t:σ) (i:κ):SU2:=
  axialSource A f a route (d.symm t) (e.symm i)

theorem actualAxialCandidate_chart (e:ι≃κ) (d:τ≃σ)
    (next:ι→Step→ι) (f:ι→FlatSite n) (h:ι→FlatSite m)
    (A:Config n) (B:Config m) (g:ι→SU2)
    (a:τ→ι) (route:τ→ι→List Step)
    (hc:∀ t i,alignedForward next f h A B g (a t) (route t i))
    (he:∀ t i,pathEnd next (a t) (route t i)=i)
    (t:τ) (i:ι):
    axialTarget A f a route e d (d t) (e i)=
      g (a t)*axialSource B h a route t i*(g i)⁻¹:=by
  unfold axialTarget axialSource
  simp only [Equiv.symm_apply_apply]
  rw [fundamental_path_forward_chart next f h A B g _ _ (hc t i),he t i]

theorem actualSiteBranch_chart (e:ι≃κ) (d:τ≃σ)
    (next:ι→Step→ι) (f:ι→FlatSite n) (h:ι→FlatSite m)
    (A:Config n) (B:Config m) (g u:ι→SU2) (v:κ→SU2) (r:ι)
    (a:τ→ι) (route:τ→ι→List Step)
    (hc:∀ t i,alignedForward next f h A B g (a t) (route t i))
    (he:∀ t i,pathEnd next (a t) (route t i)=i)
    (ok ok':Prop) [Decidable ok] [Decidable ok'] (ho:ok↔ok')
    (hm:ok→∀ i,v (e i)=originalFrameChange944 r g u i) (t:τ) (i:ι):
    originalPhysicalSiteBranch944 ok' (e r) v (axialTarget A f a route e d) (d t) (e i)=
      originalFrameChange944 r g (originalPhysicalSiteBranch944 ok r u (axialSource B h a route) t) i:=
  originalPhysicalSiteBranch_chart944 e d r ok ok' u v (axialSource B h a route)
    (axialTarget A f a route e d) g (fun t=>g (a t)) ho hm
    (actualAxialCandidate_chart e d next f h A B g a route hc he) i t

end
end XuGap.ActualStationaryActualAxialPathChart944
#print axioms XuGap.ActualStationaryActualAxialPathChart944.actualAxialCandidate_chart
#print axioms XuGap.ActualStationaryActualAxialPathChart944.actualSiteBranch_chart
