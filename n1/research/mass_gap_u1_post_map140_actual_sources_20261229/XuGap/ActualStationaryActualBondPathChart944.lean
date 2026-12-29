import XuGap.ActualStationaryActualSitePathChart944
import XuGap.ActualStationaryBondBranchComplete944

/-! Actual original bond X_x assembled from the two selected rooted
site frames and literal fundamental path. Same shared physical sample
labels. No independent target sample supplied. -/
namespace XuGap.ActualStationaryActualBondPathChart944
open XuGap
open XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Config SU2)
open XuGap.ActualMagneticSignedPaths (Step)
open XuGap.ActualStationaryFundamentalPath944
open XuGap.ActualStationaryFundamentalLocalChart944
open XuGap.ActualStationaryFundamentalForwardChart944
noncomputable section
variable {n m:ℕ} [NeZero n] [NeZero m]
variable {ι α β:Type}

def bondSample (A:Config n) (f:ι→FlatSite n) (H K:ι→SU2)
    (start finish:α→ι) (route:α→List Step) (i:α):SU2:=
  H (start i)*fundamentalPath A (f (start i)) (route i)*(K (finish i))⁻¹

theorem actualBondSample_chart (d:α≃β)
    (next:ι→Step→ι) (f:ι→FlatSite n) (h:ι→FlatSite m)
    (A:Config n) (B:Config m) (g H K:ι→SU2) (r s:ι)
    (H' K':ι→SU2) (start finish:α→ι) (route:α→List Step)
    (hc:∀ i,alignedForward next f h A B g (start i) (route i))
    (he:∀ i,pathEnd next (start i) (route i)=finish i)
    (hH:∀ i,H' i=originalFrameChange944 r g H i)
    (hK:∀ i,K' i=originalFrameChange944 s g K i) (i:α):
    (fun j=>bondSample A f H' K' start finish route (d.symm j)) (d i)=
      g r*bondSample B h H K start finish route i*(g s)⁻¹:=by
  simp only [Equiv.symm_apply_apply,bondSample]
  rw [hH,hK,fundamental_path_forward_chart next f h A B g _ _ (hc i),he i]
  exact originalCrossFrameSample944 r s (start i) (finish i) g H K _

theorem actualBondBranch_chart [Fintype α] [Fintype β] (d:α≃β)
    (next:ι→Step→ι) (f:ι→FlatSite n) (h:ι→FlatSite m)
    (A:Config n) (B:Config m) (g H K:ι→SU2) (r s:ι)
    (H' K':ι→SU2) (start finish:α→ι) (route:α→List Step)
    (hc:∀ i,alignedForward next f h A B g (start i) (route i))
    (he:∀ i,pathEnd next (start i) (route i)=finish i)
    (hH:∀ i,H' i=originalFrameChange944 r g H i)
    (hK:∀ i,K' i=originalFrameChange944 s g K i)
    (ref w:α→ℝ) (ref' w':β→ℝ) (Q Q':SU2) (δ:ℝ)
    (hr:∀ i,ref i=ref' (d i)) (hw:∀ i,w i=w' (d i))
    (hm:∀ R,originalNativePredictorCost944 w (bondSample B h H K start finish route) Q≤
      originalNativePredictorCost944 w (bondSample B h H K start finish route) R)
    (hm':∀ R,originalNativePredictorCost944 w' (fun j=>bondSample A f H' K' start finish route (d.symm j)) Q'≤
      originalNativePredictorCost944 w' (fun j=>bondSample A f H' K' start finish route (d.symm j)) R)
    (hu:originalNativePredictorCost944 w (bondSample B h H K start finish route) Q<δ→
      ∀ R,originalNativePredictorCost944 w (bondSample B h H K start finish route) R=
        originalNativePredictorCost944 w (bondSample B h H K start finish route) Q→R=Q)
    (i:α):
    originalPhysicalBondBranch944 w' (fun j=>bondSample A f H' K' start finish route (d.symm j)) Q' δ (d i)=
      g r*originalPhysicalBondBranch944 w (bondSample B h H K start finish route) Q δ i*(g s)⁻¹ ∧
    originalPhysicalBondWeight944 ref' w' (fun j=>bondSample A f H' K' start finish route (d.symm j)) Q' δ (d i)=
      originalPhysicalBondWeight944 ref w (bondSample B h H K start finish route) Q δ i:=
  originalPhysicalBondBranch_completeChart944 d ref w ref' w'
    (bondSample B h H K start finish route)
    (fun j=>bondSample A f H' K' start finish route (d.symm j)) (g r) (g s) Q Q' δ
    hr hw (actualBondSample_chart d next f h A B g H K r s H' K' start finish route hc he hH hK)
    hm hm' hu i

end
end XuGap.ActualStationaryActualBondPathChart944
#print axioms XuGap.ActualStationaryActualBondPathChart944.actualBondSample_chart
#print axioms XuGap.ActualStationaryActualBondPathChart944.actualBondBranch_chart
