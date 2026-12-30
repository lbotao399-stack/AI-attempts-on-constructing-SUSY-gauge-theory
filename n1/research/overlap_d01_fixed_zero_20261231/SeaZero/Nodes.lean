import SeaZero.Polynomial

/-! Positive interpolation nodes shared by all gauge fields, heights and test functions at a given word length. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaZero

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open Polynomial

def grid (j : ℕ) : ℝ := ((j:ℝ) + 1)⁻¹

theorem grid_pos (j : ℕ) : 0 < grid j := by
  unfold grid
  positivity

theorem grid_le (j : ℕ) : grid j ≤ 1 :=
  inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))

theorem grid_injective : Function.Injective grid := by
  intro i j h
  have e := inv_injective h
  have e' : (i:ℝ) = (j:ℝ) := add_right_cancel (b:=1) e
  exact_mod_cast e'

def weights (d : ℕ) (j : Fin (d+1)) : ℂ[X] :=
  Lagrange.basis Finset.univ (fun i : Fin (d+1) => (grid i.val : ℂ)) j

def factor (d : ℕ) (j : Fin (d+1)) (m : ℝ) : ℂ :=
  (weights d j).eval (m:ℂ)

theorem weight_cont (d : ℕ) (j : Fin (d+1)) : Continuous (factor d j) :=
  (weights d j).continuous.comp Complex.continuous_ofReal

theorem reconstruct {d : ℕ} {g : ℝ → ℂ} (h : DegreeBound d g) (m : ℝ) :
    g m = ∑ j : Fin (d+1), factor d j m * g (grid j.val) := by
  obtain ⟨p, hp, he⟩ := h
  have hj : Set.InjOn (fun j : Fin (d+1) => (grid j.val : ℂ)) (↑(Finset.univ : Finset (Fin (d+1))) : Set _) := by
    intro i _ j _ e
    exact Fin.ext (grid_injective (Complex.ofReal_injective e))
  have hd : p.degree < ↑(Finset.univ : Finset (Fin (d+1))).card := by
    refine lt_of_le_of_lt degree_le_natDegree ?_
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_lt]
    exact Nat.lt_succ_of_le hp
  have e := congrArg (fun t : ℂ[X] => t.eval (m : ℂ)) (Lagrange.eq_interpolate hj hd)
  simp only [Lagrange.interpolate_apply, eval_finset_sum, eval_mul, eval_C, he] at e
  rw [e]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

#print axioms XuGap.SeaZero.grid
#print axioms XuGap.SeaZero.grid_pos
#print axioms XuGap.SeaZero.grid_le
#print axioms XuGap.SeaZero.grid_injective
#print axioms XuGap.SeaZero.weights
#print axioms XuGap.SeaZero.factor
#print axioms XuGap.SeaZero.weight_cont
#print axioms XuGap.SeaZero.reconstruct

end XuGap.SeaZero
