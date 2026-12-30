import SeaTranslations.Permute

/-! A unitary spin change commutes with every parallel transporter. Its charge test reduces to the four by four matrix. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaTranslations

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
variable {n : ℕ}

def liftMove (T : SpinM) (u : star T * T = 1) (v : T * star T = 1) : BasisMove n where
  V := liftSpin T
  leftU := by rw [liftSpin_star,liftSpin_mul,u,liftSpin_one]
  rightU := by rw [liftSpin_star,liftSpin_mul,v,liftSpin_one]

variable {T : SpinM} {u : star T * T = 1} {v : T * star T = 1}

theorem lift_charge [NeZero n] (e : (star T)ᵀ * chargeSpin = chargeSpin * T) :
    PreservesCharge (liftMove (n:=n) T u v) := by
  change (star (liftSpin (n:=n) T))ᵀ * liftSpin chargeSpin = liftSpin chargeSpin * liftSpin T
  rw [liftSpin_star,liftSpin_transpose,liftSpin_mul,liftSpin_mul,e]

theorem lifted_action {A B : SpinM} (e : T * A = B * T) :
    (liftMove (n:=n) T u v).actOp (liftSpin A) = liftSpin B := by
  apply BasisMove.act_eq
  change liftSpin (n:=n) T * liftSpin A = liftSpin B * liftSpin T
  rw [liftSpin_mul,liftSpin_mul,e]

theorem spin_fixed [NeZero n] (U : Config n) (μ : Fin 4) :
    (liftMove T u v).actOp (shift U μ) = shift U μ :=
  BasisMove.act_eq _ (liftSpin_shift_commute T U μ).eq

theorem lifted_slot {i j : Fin 4} (e : ∀ k, k ≠ j → T i k = 0) (x : Site n) (a : Fin 3) :
    At (liftMove T u v) (x,i,a) (x,j,a) := by
  rintro ⟨y,l,b⟩ h
  change (if x = y ∧ a = b then T i l else 0) = 0
  split
  next q =>
    apply e
    intro z
    exact h (by rw [z,q.1,q.2])
  rfl

#print axioms XuGap.SeaTranslations.liftMove
#print axioms XuGap.SeaTranslations.lift_charge
#print axioms XuGap.SeaTranslations.lifted_action
#print axioms XuGap.SeaTranslations.spin_fixed
#print axioms XuGap.SeaTranslations.lifted_slot

end XuGap.SeaTranslations
