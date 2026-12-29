import XuGap.ActualStationaryActualAxialPathChart944
import XuGap.ActualStationaryFrameGuardChart944

/-! Original §7.1 p.37 every frame branch test uses both actual
axial paths H_x^σ and the actual pair path γ^π_xx'. No independent
predicate on the target chart. -/
namespace XuGap.ActualStationaryActualFrameGuard944
open XuGap
open XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Config SU2)
open XuGap.ActualMagneticSignedPaths (Step)
open XuGap.ActualStationaryFundamentalLocalChart944
open XuGap.ActualStationaryFundamentalForwardChart944
open XuGap.ActualStationaryActualSitePathChart944
open XuGap.ActualStationaryActualAxialPathChart944
noncomputable section
variable {n m:ℕ} [NeZero n] [NeZero m]
variable {ι κ τ σ α β:Type}

def frameGuard (H:α→ι→SU2) (P:ι→ι→τ→SU2) (δ:ℝ):Prop:=
  ∀ t i j p,originalNativeChord944 (H t i*P i j p*(H t j)⁻¹)<δ

theorem actualFrameGuard_chart (e:ι≃κ) (d:τ≃σ) (b:α≃β)
    (next:ι→Step→ι) (f:ι→FlatSite n) (h:ι→FlatSite m)
    (A:Config n) (B:Config m) (g:ι→SU2)
    (a:α→ι) (route:α→ι→List Step) (pair:ι→ι→τ→List Step) (δ:ℝ)
    (hc:∀ t i,alignedForward next f h A B g (a t) (route t i))
    (he:∀ t i,pathEnd next (a t) (route t i)=i)
    (hp:∀ i j p,alignedForward next f h A B g i (pair i j p))
    (hf:∀ i j p,pathEnd next i (pair i j p)=j):
    frameGuard (axialSource B h a route) (pairSource B h pair) δ↔
      frameGuard (axialTarget A f a route e b) (pairTarget A f pair e d) δ:=by
  have ht:∀ t i j p,
    originalNativeChord944 (axialTarget A f a route e b (b t) (e i)*
      pairTarget A f pair e d (e i) (e j) (d p)*
        (axialTarget A f a route e b (b t) (e j))⁻¹)=
      originalNativeChord944 (axialSource B h a route t i*pairSource B h pair i j p*
        (axialSource B h a route t j)⁻¹):=by
    intro t i j p
    rw [actualAxialCandidate_chart e b next f h A B g a route hc he t i,
      actualAxialCandidate_chart e b next f h A B g a route hc he t j,
      pairActual_chart e d next f h A B g pair hp hf i j p]
    rw [show (g (a t)*axialSource B h a route t i*(g i)⁻¹)*
        (g i*pairSource B h pair i j p*(g j)⁻¹)*
        (g (a t)*axialSource B h a route t j*(g j)⁻¹)⁻¹ =
      g (a t)*(axialSource B h a route t i*pairSource B h pair i j p*
        (axialSource B h a route t j)⁻¹)*(g (a t))⁻¹ by group,
      originalNativeChordConj944]
  constructor
  · intro H t i j p
    have hh:=ht (b.symm t) (e.symm i) (e.symm j) (d.symm p)
    simp only [Equiv.apply_symm_apply] at hh
    unfold frameGuard at H
    rw [hh]
    exact H _ _ _ _
  · intro H t i j p
    have hh:=H (b t) (e i) (e j) (d p)
    rw [ht t i j p] at hh
    exact hh

end
end XuGap.ActualStationaryActualFrameGuard944
#print axioms XuGap.ActualStationaryActualFrameGuard944.actualFrameGuard_chart
