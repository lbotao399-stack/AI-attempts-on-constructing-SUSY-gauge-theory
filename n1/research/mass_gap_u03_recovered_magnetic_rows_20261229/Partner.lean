import Recovered.Fibre

/-! Quaternionic pairing at the block level, before reading the two spin slots. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Config Op SU2)
open XuGap.ActualNativeQColor XuGap.ActualNativeColorMatrix
open XuGap.ActualNativeSpinColorLift
open XuGap.ActualU1AdjointAlgebraU01 (adMatrix)
open XuGap.ActualMagneticSignedPaths (Step)
variable {n k : ℕ} [NeZero n] {a : ℝ} {A : Config n}
def flipIndex (i : CIndex) : CIndex := (i.1, (![1,0,3,2] : Fin 4 → Fin 4) i.2)
def signAt (i : CIndex) : ℂ := (![1,-1,1,-1] : Fin 4 → ℂ) i.2

theorem flip_twice (i : CIndex) : flipIndex (flipIndex i) = i ∧
    signAt (flipIndex i) = -signAt i := by
  rcases i with ⟨x,s⟩
  fin_cases s <;> simp [flipIndex,signAt]

def flipSlots : CIndex ≃ CIndex :=
  ⟨flipIndex,flipIndex,fun i => (flip_twice i).1,fun i => (flip_twice i).1⟩

def partner (X Y : COp) : Prop :=
  ∀ i j, colorEntry X i (flipIndex j) * -signAt j =
    signAt i * star (colorEntry Y (flipIndex i) j)

theorem partner_mul {X Y U V : COp} (p : partner X Y) (q : partner U V) :
    partner (X*U) (Y*V) := by
  intro i j
  rw [colorEntry_mul,colorEntry_mul,Finset.sum_mul,star_sum,Finset.mul_sum]
  refine Fintype.sum_equiv flipSlots _ _ (fun t => ?_)
  change _ = signAt i * star (colorEntry Y (flipIndex i) (flipIndex t) *
    colorEntry V (flipIndex t) j)
  have h := p i (flipIndex t)
  rw [(flip_twice t).1,(flip_twice t).2,neg_neg] at h
  rw [mul_assoc,q,← mul_assoc,h,star_mul]
  ring

#print axioms XuGap.MagneticGrid.Recovered.flipIndex
#print axioms XuGap.MagneticGrid.Recovered.signAt
#print axioms XuGap.MagneticGrid.Recovered.flip_twice
#print axioms XuGap.MagneticGrid.Recovered.flipSlots
#print axioms XuGap.MagneticGrid.Recovered.partner
#print axioms XuGap.MagneticGrid.Recovered.partner_mul

end XuGap.MagneticGrid.Recovered
end
