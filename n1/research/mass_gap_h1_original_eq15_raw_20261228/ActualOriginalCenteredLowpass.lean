import XuGap.ActualMovingRings
import XuGap.ActualMovingBoxWard
import XuGap.ActualMovingCoreConstant
import XuGap.ActualCenteredLowpassRings
noncomputable section
open MeasureTheory Filter Topology Real
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : JointSpectrum H) (G : Superalgebra T.resolution.smooth)
variable (p : EnergyCut (G.P 0) T.cut)
variable (E r : ℕ→ℝ) (he : ∀ i,0<E i) (hr : ∀ i,0<r i)
variable (B : ℕ→Module.End ℂ T.resolution.smooth) (Y : ℕ→H→L[ℂ] H)
variable (hY : ∀ i v,Y i v=T.cut (E i) (B i (p.core (he i).le v)))

include hY hr in
theorem actualOriginal_centeredLowpass (L R : ℝ) (hL : 0<L) (hR : ∀ i,r i*E i=L)
    (K : ℂ→ℝ) (hK : ∀ z,0≤K z)
    (hRep : ∀ i z, CutRep T (E i) (G.spinP z) (cutSpinSymbol (E i) z))
    (hSym : ∀ i x (y:Spatial), (T.shiftCore (r i • (x+spaceVector y)) (B i)).IsSymmetric)
    (hLoc : ∀ i z x (y w:Spatial),R<‖w-y‖ →
      Commute (oddDiff (G.spin z) (T.shiftCore (r i • (x+spaceVector y)) (B i)))
        (T.shiftCore (r i • (x+spaceVector w)) (B i)) ∧
      Commute (oddDiff ((G.spin z)*(G.spin z)) (T.shiftCore (r i • (x+spaceVector y)) (B i)))
        (T.shiftCore (r i • (x+spaceVector w)) (B i)))
    (hBound : ∀ i z x (y:Spatial) (v:H), ‖((↑(√(r i)):ℂ) • oddDiff (G.spin z)
      (T.shiftCore (r i • (x+spaceVector y)) (B i)) (p.core (he i).le v):T.resolution.smooth)‖≤K z*‖v‖)
    (hCont : ∀ i z x (v:H),Continuous (fun y:Spatial=>(((↑(√(r i)):ℂ) • oddDiff (G.spin z)
      (T.shiftCore (r i • (x+spaceVector y)) (B i)) (p.core (he i).le v):T.resolution.smooth):H)))
    (hScalar : ∀ i (f:𝓢(Momentum,ℂ)) (τ:ℝ),0<τ→∀ u v:T.resolution.smooth,
      ExcludesConstant (spaceSmear f (fun x=>⟪(u:H),(T.shiftCore x (B i) v:H)⟫_ℂ) τ)) :
    ∃ C : ℝ,0≤C ∧ ∀ i {τ:ℝ},0<τ→∀ g:𝓢(Momentum,ℂ), (∀ k,g k≠0→‖k‖≤4) →
      ‖shellRead g τ (T.moving (Y i) (E i) (r i))‖≤shellCost g*(C*√τ) := by
  let k (z:ℂ) := oddConstant R (K z) (K z) spatialKernel
  have hk (z:ℂ) : 0≤k z := Real.sqrt_nonneg _
  obtain ⟨C,hC,hRing⟩ := actualMoving_rings T G p k hk L hL
  refine ⟨2*C,by positivity,?_⟩
  intro i τ hτ g hg
  obtain ⟨b⟩ := T.transfers (Y i) (he i).le (hr i).le
  apply actualCentered_lowpass_ofRings (T.moving_regular (Y i) (he i).le (r i)) b
  · intro σ hσ
    apply hRing (he i) (hr i) (hR i) hσ (Y i) b (hRep i)
    intro z a ha x
    exact actualMovingBox_ofUncutWard T G p (he i) (hr i) (B i) (Y i) (hY i)
      z (hK z) x (hSym i x) (hLoc i z x) (hBound i z x) (hCont i z x) ha
  · intro σ hσ u v
    exact actualMovingCore_constant T G p (B i) (Y i) (he i) (hr i) hσ (hY i) centerTest.test
      (hScalar i (inverseKernel centerTest.test) (σ/r i) (div_pos hσ (hr i))) u v
  · exact hτ
  · exact hg

#print axioms XuGap.actualOriginal_centeredLowpass
end XuGap