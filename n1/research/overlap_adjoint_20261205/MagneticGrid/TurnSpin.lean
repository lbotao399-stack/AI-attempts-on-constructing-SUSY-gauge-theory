import GridShifts

/-!
# Linear spin action reversing the two Fourier coordinates
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

open Module Submodule Finset
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {α β : Type} [Fintype α] [Fintype β]
open XuGap.MagneticSpin947 (Spin gamma g1 g2 g3 g4)
open XuGap.MagneticGammaHermitian947 (gammaLI)

def turnSpin (v : Spin) : Spin := !₂[v 3,-v 2,v 1,-v 0]

def turnUnit : Spin →ₗᵢ[ℂ] Spin where
  toFun := turnSpin
  map_add' u v := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [turnSpin] <;> abel
  map_smul' c v := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [turnSpin]
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_four,Fin.sum_univ_four]
    simp [turnSpin]
    ring

def reverseAxis (i : Fin 4) : Bool := (i == 1) || (i == 3)

def reverseTwo (T : Directions E) : Directions E :=
  fun i => if reverseAxis i then (T i).symm else T i

theorem turn_gamma (i : Fin 4) (v : Spin) :
    gamma i (turnSpin v) =
      turnSpin (gamma i (if reverseAxis i then -v else v)) := by
  fin_cases i
  · change g1 (turnSpin v) = turnSpin (g1 v)
    apply PiLp.ext
    intro j
    fin_cases j <;> simp [turnSpin,g1]
  · change g2 (turnSpin v) = turnSpin (g2 (-v))
    apply PiLp.ext
    intro j
    fin_cases j <;> simp [turnSpin,g2]
  · change g3 (turnSpin v) = turnSpin (g3 v)
    apply PiLp.ext
    intro j
    fin_cases j <;> simp [turnSpin,g3]
  · change g4 (turnSpin v) = turnSpin (g4 (-v))
    apply PiLp.ext
    intro j
    fin_cases j <;> simp [turnSpin,g4]

def layerTurn : Section α →ₗ[ℂ] Section α :=
  spinOp turnUnit.toContinuousLinearMap

theorem layerTurn_eval (v : Section α) (x : α) : layerTurn v x = turnSpin (v x) := rfl

theorem layerTurn_norm (v : Section α) : ‖layerTurn v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  apply sum_congr rfl
  intro x _
  rw [show layerTurn v x = turnUnit (v x) from rfl,turnUnit.norm_map]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.turn_gamma
#print axioms XuGap.MagneticGrid.layerTurn_eval
#print axioms XuGap.MagneticGrid.layerTurn_norm
