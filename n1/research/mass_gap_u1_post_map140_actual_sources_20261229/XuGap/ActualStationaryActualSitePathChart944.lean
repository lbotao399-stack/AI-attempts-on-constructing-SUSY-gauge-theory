import XuGap.ActualStationaryFundamentalForwardChart944
import XuGap.ActualStationarySiteFrameChart944

/-! Actual original all-pair frame costs assembled from the same
complete literal fundamental path roster, on two different periods.
The second chart path values are not independently fitted variables. -/
namespace XuGap.ActualStationaryActualSitePathChart944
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

def pairSource (A:Config n) (f:ι→FlatSite n) (route:ι→ι→τ→List Step)
    (i j:ι) (t:τ):SU2:=fundamentalPath A (f i) (route i j t)

def pairTarget (A:Config n) (f:ι→FlatSite n) (route:ι→ι→τ→List Step)
    (e:ι≃κ) (d:τ≃σ) (i j:κ) (t:σ):SU2:=
  pairSource A f route (e.symm i) (e.symm j) (d.symm t)

theorem pairActual_chart (e:ι≃κ) (d:τ≃σ)
    (next:ι→Step→ι) (f:ι→FlatSite n) (h:ι→FlatSite m)
    (A:Config n) (B:Config m) (g:ι→SU2)
    (route:ι→ι→τ→List Step)
    (hc:∀ i j t,alignedForward next f h A B g i (route i j t))
    (he:∀ i j t,pathEnd next i (route i j t)=j)
    (i j:ι) (t:τ):
    pairTarget A f route e d (e i) (e j) (d t)=g i*pairSource B h route i j t*(g j)⁻¹:=by
  unfold pairTarget pairSource
  simp only [Equiv.symm_apply_apply]
  rw [fundamental_path_forward_chart next f h A B g i (route i j t) (hc i j t),he i j t]

theorem actualPairFrameMinimum_chart [Fintype ι] [Fintype κ] [Fintype τ] [Fintype σ] (e:ι≃κ) (d:τ≃σ)
    (next:ι→Step→ι) (f:ι→FlatSite n) (h:ι→FlatSite m)
    (A:Config n) (B:Config m) (g u:ι→SU2) (v:κ→SU2) (r:ι)
    (route:ι→ι→τ→List Step)
    (w:ι→ι→τ→ℝ) (w':κ→κ→σ→ℝ)
    (hc:∀ i j t,alignedForward next f h A B g i (route i j t))
    (he:∀ i j t,pathEnd next i (route i j t)=j)
    (hw:∀ i j t,w i j t=w' (e i) (e j) (d t))
    (hr:u r=1) (hr':v (e r)=1)
    (hm:∀ k:ι→SU2,k r=1→ originalFrameFunctional944 w (pairSource B h route) u≤
      originalFrameFunctional944 w (pairSource B h route) k)
    (hu:∀ k:ι→SU2,k r=1→ originalFrameFunctional944 w (pairSource B h route) k=
      originalFrameFunctional944 w (pairSource B h route) u→k=u)
    (hm':∀ k:κ→SU2,k (e r)=1→ originalFrameFunctional944 w' (pairTarget A f route e d) v≤
      originalFrameFunctional944 w' (pairTarget A f route e d) k):
    v=fun i=>originalFrameChange944 r g u (e.symm i):=
  originalFrameMinimum_chart944 e d r w w' (pairSource B h route) (pairTarget A f route e d)
    g u v hw (pairActual_chart e d next f h A B g route hc he) hr hr' hm hu hm'

end
end XuGap.ActualStationaryActualSitePathChart944
#print axioms XuGap.ActualStationaryActualSitePathChart944.pairActual_chart
#print axioms XuGap.ActualStationaryActualSitePathChart944.actualPairFrameMinimum_chart
