import ActualClipAsinPhysicalRebind432
import ActualFrameExpScalarAndChord432

/-! Exact physical compatible-clip matrix source, now all three named
scalar premises discharged. No selected score, Gaussian or path family.
Candidate source; native replay pending. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
 XuGap.ActualRepairCompactAngle851 XuGap.ActualRepairClippedField851
 XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairedGaugeFrame851
 XuGap.ActualReplicaStraight851 XuGap.ActualReplicaParent851 XuGap.ActualReplicaPlaquette851
open scoped Matrix

theorem actualSmoothClipMatrix_eq_exact (u : SU2) (d0 : ℝ) (hd : 0<d0)
    (hsmall : 2*d0<1) (χ : ℝ→ℝ) (hχ : ∀s,4≤s→χ s=0) :
    actualSmoothClipMatrix u d0 χ = fundamental (compactClip u d0 χ) :=
  actualSmoothClipMatrix_eq_asin_bound u d0 hd hsmall χ hχ
    actualFrameCosSquareEval actualFrameSincSquareEval actualFrameSincZero

variable {n m : ℕ} [NeZero n] [NeZero m]

theorem actualSmoothClippedLink_eq_exact
    (V R : Config n) (d0 : ℝ) (hd : 0<d0) (hsmall : 2*d0<1)
    (χ : ℝ→ℝ) (hχ : ∀s,4≤s→χ s=0) (l : Link n) :
    actualSmoothClippedLink V R d0 χ l = fundamental (clippedField V R d0 χ l) :=
  actualSmoothClippedLink_eq V R d0 χ l
    (actualSmoothClipMatrix_eq_exact (V l*(R l)⁻¹) d0 hd hsmall χ hχ)

/-- Actual repairedFine in its own rooted physical gauge, then undone.
The raw source V, reference Ustar and frame g remain literal, not
independent clipped or refitted matrix data. -/
def actualSmoothRepairedFineLink (L : ℕ) (Ustar : Config m) (V : Config n)
    (g : Site n→SU2) (d0 : ℝ) (χ : ℝ→ℝ) (l : Link n) : Mat2 :=
  fundamental (g l.1) *
    actualSmoothClippedLink (gaugeFrame (fun x=>(g x)⁻¹) V)
      (centeredReplica L Ustar) d0 χ l *
    fundamental ((g (advance l.1 l.2))⁻¹)

theorem actualSmoothRepairedFineLink_eq
    (L : ℕ) (Ustar : Config m) (V : Config n) (g : Site n→SU2)
    (d0 : ℝ) (hd : 0<d0) (hsmall : 2*d0<1)
    (χ : ℝ→ℝ) (hχ : ∀s,4≤s→χ s=0) (l : Link n) :
    actualSmoothRepairedFineLink L Ustar V g d0 χ l =
      fundamental (repairedFine L Ustar V g d0 χ l) := by
  have hlink := actualSmoothClippedLink_eq_exact
    (gaugeFrame (fun x=>(g x)⁻¹) V) (centeredReplica L Ustar)
    d0 hd hsmall χ hχ l
  unfold actualSmoothRepairedFineLink repairedFine
  rw [hlink]
  change _ = fundamental (g l.1 *
    clippedField (gaugeFrame (fun x=>(g x)⁻¹) V)
      (centeredReplica L Ustar) d0 χ l * (g (advance l.1 l.2))⁻¹)
  rw [fund_mul,fund_mul]

end Step17Source.Occupied.HardTwo
