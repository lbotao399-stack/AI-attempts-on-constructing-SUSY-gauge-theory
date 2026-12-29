import XuGap.ActualStationaryActualFrameGuard944

/-! Original fallback axial eligibility is its literal finite physical
edge and plaquette chord sums on the same common held lift. Every
actual candidate's raw path H, each original edge step and each closed
plaquette route is retained. -/
namespace XuGap.ActualStationaryActualEligibility944
open scoped BigOperators
open XuGap
open XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Config SU2)
open XuGap.ActualMagneticSignedPaths (Step)
open XuGap.ActualStationaryFundamentalPath944
open XuGap.ActualStationaryFundamentalLocalChart944
open XuGap.ActualStationaryFundamentalForwardChart944
open XuGap.ActualStationaryActualAxialPathChart944
noncomputable section
variable {n m:ℕ} [NeZero n] [NeZero m]
variable {ι κ α β E E' P P':Type} [Fintype E] [Fintype E'] [Fintype P] [Fintype P']

theorem actualAxialEligibility_chart (e:ι≃κ) (b:α≃β) (d:E≃E') (p:P≃P')
    (next:ι→Step→ι) (f:ι→FlatSite n) (h:ι→FlatSite m)
    (A:Config n) (B:Config m) (g:ι→SU2)
    (a:α→ι) (route:α→ι→List Step)
    (source target:E→ι) (step:E→Step) (base:P→ι) (loop:P→List Step) (c:ℝ)
    (hc:∀ t i,alignedForward next f h A B g (a t) (route t i))
    (he:∀ t i,pathEnd next (a t) (route t i)=i)
    (hedge:∀ i,alignedForward next f h A B g (source i) [step i])
    (hEnd:∀ i,next (source i) (step i)=target i)
    (hloop:∀ i,alignedForward next f h A B g (base i) (loop i))
    (hclosed:∀ i,pathEnd next (base i) (loop i)=base i)
    (t:α):
    ((∑ i,originalNativeChord944 (axialSource B h a route t (source i)*
        fundamentalPath B (h (source i)) [step i]*(axialSource B h a route t (target i))⁻¹))
        ≤c*∑ i,originalNativeChord944 (fundamentalPath B (h (base i)) (loop i)))↔
    ((∑ i:E',originalNativeChord944 (axialTarget A f a route e b (b t) (e (source (d.symm i)))*
        fundamentalPath A (f (source (d.symm i))) [step (d.symm i)]*
          (axialTarget A f a route e b (b t) (e (target (d.symm i))))⁻¹))
        ≤c*∑ i:P',originalNativeChord944 (fundamentalPath A (f (base (p.symm i))) (loop (p.symm i)))):=by
  apply originalNativeEligibility_chart944 d p _ _ _ _ (fun _=>g (a t)) (fun i=>g (base i)) c
  · intro i
    simp only [Equiv.symm_apply_apply]
    rw [actualAxialCandidate_chart e b next f h A B g a route hc he t (source i),
      actualAxialCandidate_chart e b next f h A B g a route hc he t (target i),
      fundamental_path_forward_chart next f h A B g (source i) [step i] (hedge i)]
    simp only [pathEnd,hEnd i]
    group
  · intro i
    simp only [Equiv.symm_apply_apply]
    rw [fundamental_path_forward_chart next f h A B g (base i) (loop i) (hloop i),
      hclosed i]

end
end XuGap.ActualStationaryActualEligibility944
#print axioms XuGap.ActualStationaryActualEligibility944.actualAxialEligibility_chart
