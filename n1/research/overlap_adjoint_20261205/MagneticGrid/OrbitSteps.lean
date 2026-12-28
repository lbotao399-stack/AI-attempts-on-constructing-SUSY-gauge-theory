import GridShifts
import GroundCount

/-!
# Unitary magnetic translations of the two oscillator factors
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Module Submodule Finset
variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {L M : ℕ}
  (p : Orbit ι L) (q : Orbit κ M)

open XuGap.MagneticSpin947 (Spin gamma g1 g2 g3 g4)
open Complex

def turnPhase (j : ZMod L) := Complex.exp (-((angle j : ℂ)*I))

theorem turn_norm (j : ZMod L) : ‖turnPhase j‖=1 := by
  rw [turnPhase,exp_neg,norm_inv,norm_exp_ofReal_mul_I,inv_one]

theorem turn_sine (j : ZMod L) :
    (1/2:ℂ)*(turnPhase j-(turnPhase j)⁻¹) = -I*(Real.sin (angle j):ℂ) := by
  rw [turnPhase,← exp_neg,neg_neg,←neg_mul,Complex.exp_mul_I,
    Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,Complex.ofReal_sin]
  ring

theorem turn_cosine (j : ZMod L) :
    turnPhase j-2+(turnPhase j)⁻¹ = -(diagonal j:ℂ) := by
  rw [turnPhase,← exp_neg,neg_neg,←neg_mul,Complex.exp_mul_I,
    Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,diagonal]
  push_cast
  ring

def orbitSteps : Directions (Section (ι × κ)) :=
  ![weightedStep (p.forward.prodCongr (Equiv.refl κ)) (fun _ => 1) (fun _ => norm_one),
    weightedStep (Equiv.refl _) (fun x => turnPhase (p.level x.1)) (fun _ => turn_norm _),
    weightedStep ((Equiv.refl ι).prodCongr q.forward) (fun _ => 1) (fun _ => norm_one),
    weightedStep (Equiv.refl _) (fun x => turnPhase (q.level x.2)) (fun _ => turn_norm _)]

theorem center_x (u : Section (ι × κ)) (i : ι) (j : κ) :
    meanDelta (orbitSteps p q 0) u (i,j) =
      (1/2:ℂ) • (u (p.forward i,j)-u (p.forward.symm i,j)) := by
  change (1/2:ℂ) • ((1:ℂ) • u (p.forward i,j) - (1:ℂ)⁻¹ • u (p.forward.symm i,j)) = _
  rw [one_smul,inv_one,one_smul]

theorem center_z (u : Section (ι × κ)) (i : ι) (j : κ) :
    meanDelta (orbitSteps p q 2) u (i,j) =
      (1/2:ℂ) • (u (i,q.forward j)-u (i,q.forward.symm j)) := by
  change (1/2:ℂ) • ((1:ℂ) • u (i,q.forward j) - (1:ℂ)⁻¹ • u (i,q.forward.symm j)) = _
  rw [one_smul,inv_one,one_smul]

theorem center_y (u : Section (ι × κ)) (i : ι) (j : κ) :
    meanDelta (orbitSteps p q 1) u (i,j) =
      (-I*(Real.sin (angle (p.level i)):ℂ)) • u (i,j) := by
  change (1/2:ℂ) • (turnPhase (p.level i) • u (i,j) -
    (turnPhase (p.level i))⁻¹ • u (i,j)) = _
  rw [←sub_smul,smul_smul,turn_sine]

theorem center_t (u : Section (ι × κ)) (i : ι) (j : κ) :
    meanDelta (orbitSteps p q 3) u (i,j) =
      (-I*(Real.sin (angle (q.level j)):ℂ)) • u (i,j) := by
  change (1/2:ℂ) • (turnPhase (q.level j) • u (i,j) -
    (turnPhase (q.level j))⁻¹ • u (i,j)) = _
  rw [←sub_smul,smul_smul,turn_sine]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.turn_norm
#print axioms XuGap.MagneticGrid.turn_sine
#print axioms XuGap.MagneticGrid.turn_cosine
#print axioms XuGap.MagneticGrid.center_x
#print axioms XuGap.MagneticGrid.center_z
#print axioms XuGap.MagneticGrid.center_y
#print axioms XuGap.MagneticGrid.center_t
