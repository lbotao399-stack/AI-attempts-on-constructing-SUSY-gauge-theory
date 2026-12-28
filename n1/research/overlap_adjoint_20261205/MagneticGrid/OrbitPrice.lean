import CrossPhase
import CharacterBound
import OrbitSteps
import LocalizedWord

/-!
# Exact central plaquettes in Fourier coordinates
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
open XuGap.NativeFourier947 (stdChar_norm stdChar_star)
open AddChar

theorem orbit_first (v : Section (ι × κ)) (i : ι) (j : κ) :
    orbitSteps p q 0 v (i,j) = v (p.forward i,j) := one_smul ℂ _

theorem orbit_second (v : Section (ι × κ)) (i : ι) (j : κ) :
    orbitSteps p q 1 v (i,j) = turnPhase (p.level i) • v (i,j) := rfl

theorem orbit_third (v : Section (ι × κ)) (i : ι) (j : κ) :
    orbitSteps p q 2 v (i,j) = v (i,q.forward j) := one_smul ℂ _

theorem orbit_fourth (v : Section (ι × κ)) (i : ι) (j : κ) :
    orbitSteps p q 3 v (i,j) = turnPhase (q.level j) • v (i,j) := rfl

theorem turn_next [NeZero L] (k : ZMod L) :
    turnPhase (k+1) = ZMod.stdAddChar (-(1:ZMod L)) * turnPhase k := by
  rw [turn_character,turn_character,←map_add_eq_mul,neg_add_rev]

theorem orbit_price [NeZero L] [NeZero M] {b : ℝ} (hb : 0 ≤ b)
    (l : ‖ZMod.stdAddChar (-(1:ZMod L))-1‖ ≤ b)
    (m : ‖ZMod.stdAddChar (-(1:ZMod M))-1‖ ≤ b) :
    plaquetteCost (orbitSteps p q) b := by
  let T := orbitSteps p q
  have a01 : crossCost (T 0) (T 1) b := by
    apply cross_phase _ _ _ l
    intro v
    apply PiLp.ext
    rintro ⟨i,j⟩
    simp only [T,orbit_first,orbit_second,PiLp.smul_apply,p.step,turn_next,smul_smul]
  have a23 : crossCost (T 2) (T 3) b := by
    apply cross_phase _ _ _ m
    intro v
    apply PiLp.ext
    rintro ⟨i,j⟩
    simp only [T,orbit_third,orbit_fourth,PiLp.smul_apply,q.step,turn_next,smul_smul]
  have a02 : crossCost (T 0) (T 2) b := by
    apply cross_trivial _ _ hb
    intro v
    apply PiLp.ext
    rintro ⟨i,j⟩
    rw [show T=orbitSteps p q from rfl,orbit_first,orbit_third,orbit_third,orbit_first]
  have a03 : crossCost (T 0) (T 3) b := by
    apply cross_trivial _ _ hb
    intro v
    apply PiLp.ext
    rintro ⟨i,j⟩
    simp only [T,orbit_first,orbit_fourth]
  have a12 : crossCost (T 1) (T 2) b := by
    apply cross_trivial _ _ hb
    intro v
    apply PiLp.ext
    rintro ⟨i,j⟩
    simp only [T,orbit_second,orbit_third]
  have a13 : crossCost (T 1) (T 3) b := by
    apply cross_trivial _ _ hb
    intro v
    apply PiLp.ext
    rintro ⟨i,j⟩
    simp only [T,orbit_second,orbit_fourth]
    exact smul_comm _ _ _
  have diag (i : Fin 4) : crossCost (T i) (T i) b := cross_trivial _ _ hb (fun _ => rfl)
  intro i j
  change crossCost (T i) (T j) b
  fin_cases i <;> fin_cases j
  · exact diag 0
  · exact a01
  · exact a02
  · exact a03
  · exact cross_reorder a01
  · exact diag 1
  · exact a12
  · exact a13
  · exact cross_reorder a02
  · exact cross_reorder a12
  · exact diag 2
  · exact a23
  · exact cross_reorder a03
  · exact cross_reorder a13
  · exact cross_reorder a23
  · exact diag 3

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.orbit_first
#print axioms XuGap.MagneticGrid.orbit_second
#print axioms XuGap.MagneticGrid.orbit_third
#print axioms XuGap.MagneticGrid.orbit_fourth
#print axioms XuGap.MagneticGrid.turn_next
#print axioms XuGap.MagneticGrid.orbit_price
