import XuGap.ActualDiagonalNativeCore
import XuGap.ActualRapidFieldCompositePlateau
noncomputable section
open Filter Topology
open scoped InnerProductSpace BigOperators
namespace XuGap
namespace ActualUltraPreHilbert
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (U:Ultrafilter ℕ) (S:JointSpectrum H) (e:ℕ→ℝ) (hp:∀ n,0<e n)
variable (F:ℕ→Module.End ℂ S.resolution.smooth) (d:ℕ) (hRaw:ActualRawEq13 S e F d)
variable (hCut:∀ n (E:ℝ),0≤E→∀ x:S.resolution.smooth,
    S.cut (e n*E) (F n x)=(F n (originalSmoothCut S (e n*E) x):H))

include hCut in
theorem actualDiagonal_core_preserve (m:ℕ)
    (x:(actualJointSpectrum U S e (fun n=>(hp n).le) hp).resolution.smooth)
    (hx:scaledCut U S e (fun n=>(hp n).le) m (Nat.cast_nonneg m) x=(x:Hilbert U S e (fun n=>(hp n).le))) :
    scaledCut U S e (fun n=>(hp n).le) m (Nat.cast_nonneg m)
      ((actualDiagonalRapid U S e hp F d hRaw).linear _ x)=
      (actualDiagonalRapid U S e hp F d hRaw).value _ x := by
  change scaledCut U S e (fun n=>(hp n).le) m (Nat.cast_nonneg m)
    ((actualDiagonalRapid U S e hp F d hRaw).value _ x)=_
  rw [actualDiagonal_core_exact U S e hp F d hRaw hCut m x hx,←ContinuousLinearMap.mul_apply]
  rw [nativeLimitBlock_left U S e (fun n=>(hp n).le) _ le_rfl]

variable (G:ℕ→Module.End ℂ S.resolution.smooth) (q:ℕ) (hG:ActualRawEq13 S e G q)
variable (hGCut:∀ n (E:ℝ),0≤E→∀ x:S.resolution.smooth,
    S.cut (e n*E) (G n x)=(G n (originalSmoothCut S (e n*E) x):H))

include hCut hGCut in
theorem actualDiagonal_pair_core (m:ℕ)
    (x:(actualJointSpectrum U S e (fun n=>(hp n).le) hp).resolution.smooth)
    (hx:scaledCut U S e (fun n=>(hp n).le) m (Nat.cast_nonneg m) x=(x:Hilbert U S e (fun n=>(hp n).le))) :
    (actualDiagonalRapid U S e hp F d hRaw).value _
      ((actualDiagonalRapid U S e hp G q hG).linear _ x)=
      (((nativeBoundedBlock S e (actualDiagonalBlocks S e hp F d hRaw) m m).limit U S e (fun n=>(hp n).le)) *
      ((nativeBoundedBlock S e (actualDiagonalBlocks S e hp G q hG) m m).limit U S e (fun n=>(hp n).le))) x := by
  rw [actualDiagonal_core_exact U S e hp F d hRaw hCut m _ (actualDiagonal_core_preserve U S e hp G q hG hGCut m x hx)]
  change nativeLimitBlock U S e (fun n=>(hp n).le) _ m m ((actualDiagonalRapid U S e hp G q hG).value _ x)=_
  rw [actualDiagonal_core_exact U S e hp G q hG hGCut m x hx]
  rfl
#print axioms XuGap.ActualUltraPreHilbert.actualDiagonal_core_preserve
#print axioms XuGap.ActualUltraPreHilbert.actualDiagonal_pair_core
end ActualUltraPreHilbert
end XuGap
