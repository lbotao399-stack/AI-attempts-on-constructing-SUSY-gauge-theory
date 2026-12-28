import NativeReality

/-!
# The physical antiunitary acts on the sampled matrix in the same frame
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config Op Site Slot)
open XuGap.ActualNativePhysicalSignMatrix
open XuGap.ActualNativePhysicalSignDefect
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativeSpectralProjection
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativeTorusWeight (torusShift torusWeight torusWeight_ge)
open XuGap.ActualNativeQColor (COp)
open XuGap.ActualNativeSpinColorLift
open XuGap.ActualNativePhysicalSignSize
variable {n : ℕ} [NeZero n] {δ : ℝ} {A : Config n}
open XuGap.ActualNativePhysicalSignJ
open XuGap.ActualNativeSpectralReality
open XuGap.ActualMagneticGraphProjector
variable {M N : Matrix (FullIndex n) (FullIndex n) ℂ}
open XuGap.MagneticSpin947 (Spin spinJ)
open XuGap.ActualNativeBandSpinReality (spinJ_entry)

theorem native_partner (u : Fiber) (j : Fin 3) :
    fromSpin (physicalJ u j) = spinJ (fromSpin (u j)) := by
  apply toSpin.injective
  rw [spin_cancel]
  apply asSite.injective
  have e : toPhysical (fromSpin (u j)) = asSite (u j) :=
    congrArg asSite (spin_cancel (u j))
  have f := physical_pair (fromSpin (u j))
  rw [e] at f
  exact f

theorem j_vector (v : FullIndex n → ℂ) (i : FullIndex n) :
    (jMatrix n *ᵥ v) i = jSign i * v (jRev i) := by
  rw [mulVec,dotProduct,Finset.sum_eq_single (jRev i)]
  · simp [jMatrix]
  · intro j _ ne
    simp [jMatrix,ne.symm]
  · simp

theorem partner_array (v : Fields n) :
    nativeVector n (gridJ physicalJ v) = -(jMatrix n *ᵥ star (nativeVector n v)) := by
  funext i
  rw [Pi.neg_apply,j_vector,Pi.star_apply]
  let x := (neutralSite n).symm i.1
  change fromSpin ((gridJ physicalJ v) x i.2.1) i.2.2 =
    -(jSign i * star (fromSpin (v x i.2.1) (Fin.rev i.2.2)))
  rw [gridJ_apply,PiLp.neg_apply,map_neg,PiLp.neg_apply,native_partner,spinJ_entry]
  rfl

theorem native_commute (h : nativeReal M) (v : Fields n) :
    onFields (pullMatrix M) (gridJ physicalJ v) =
      gridJ physicalJ (onFields (pullMatrix M) v) := by
  have e : star (M *ᵥ nativeVector n v) = M.map star *ᵥ star (nativeVector n v) :=
    funext (RingHom.map_mulVec (starRingEnd ℂ) M (nativeVector n v))
  apply native_injective n
  rw [pull_action,partner_array,partner_array,pull_action,e,mulVec_neg,mulVec_mulVec,
    mulVec_mulVec,show M * jMatrix n = jMatrix n * M.map star from h]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.native_partner
#print axioms XuGap.MagneticGrid.j_vector
#print axioms XuGap.MagneticGrid.partner_array
#print axioms XuGap.MagneticGrid.native_commute
