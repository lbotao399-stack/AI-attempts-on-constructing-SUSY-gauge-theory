import ModePrice

/-!
# Pay every triple including those meeting the removed zero frequency
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset
open XuGap.NativeFourier947 XuGap.NativeFourierParseval947 XuGap.NativeFourierGradient947
open XuGap.NativeSmoothBandGradient947
open XuGap.MagneticSpin947 (Spin)
open XuGap.NativeActualSmoothBand947 (smoothBandOperator smoothBandGradient_uniform)
open XuGap.ActualNativeInverseSum XuGap.ActualNativeSobolev
variable {n : ℕ} [NeZero n]

def centeredGreen (m : ℕ) (i : Fin 4) (k : FlatSite n) : SpinOp :=
  (green m k - green m (k+coordinateStep i))+(green m k - green m (k-coordinateStep i))

def tripleWeight (k q l : FlatSite n) := 1+modeSize k^3+modeSize q^3+modeSize l^3

omit [NeZero n] in
theorem tripleWeight_nonneg (k q l : FlatSite n) : 0 ≤ tripleWeight k q l := by
  unfold tripleWeight
  have := modeSize_nonneg k
  have := modeSize_nonneg q
  have := modeSize_nonneg l
  positivity

theorem triple_zero (k q l : FlatSite n) (e : k=0 ∨ q=0 ∨ l=0) :
    (n:ℝ)^3 ≤ tripleWeight k q l := by
  have u (x : FlatSite n) := pow_nonneg (modeSize_nonneg x) 3
  unfold tripleWeight
  rcases e with rfl|rfl|rfl <;> rw [modeSize_zero]
  · linarith only [u q,u l]
  · linarith only [u k,u l]
  · linarith only [u k,u q]

theorem green_short (m : ℕ) (k q l : FlatSite n) (e : k=0 ∨ q=0 ∨ l=0) :
    ‖(green m k-green m q)+(green m k-green m l)‖ ≤
      greenPrice*(n:ℝ)⁻¹^2*tripleWeight k q l := by
  have r := rootGradient_pos
  have s := moment_nonneg
  have u (x : FlatSite n) := (green_bound m x).trans
    (mul_le_mul_of_nonneg_left (modeSize_bound x) r.le)
  have a : 4*rootGradient ≤ greenPrice := le_add_of_nonneg_right (by positivity)
  have p := greenPrice_pos
  calc
    _ ≤ (‖green m k‖+‖green m q‖)+(‖green m k‖+‖green m l‖) :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_sub_le _ _))
    _ ≤ (4*rootGradient)*n := by linarith only [u k,u q,u l]
    _ ≤ greenPrice*n := mul_le_mul_of_nonneg_right a (by positivity)
    _ = greenPrice*(n:ℝ)⁻¹^2*(n:ℝ)^3 := by
      have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (triple_zero k q l e) (by positivity)

theorem green_triple (m : ℕ) (i : Fin 4) (k : FlatSite n) :
    ‖centeredGreen m i k‖ ≤ greenPrice*(n:ℝ)⁻¹^2*
      tripleWeight k (k+coordinateStep i) (k-coordinateStep i) := by
  by_cases e : k = 0 ∨ k+coordinateStep i = 0 ∨ k-coordinateStep i = 0
  · exact green_short m _ _ _ e
  push_neg at e
  refine (resolvent_norm (green_spec m _ e.1).1 (green_spec m _ e.2.1).2.1
    (green_spec m _ e.2.2).2.1 (flat_step m k i) (symbol_back m k i) (flat_center m k i)).trans ?_
  have p := rootGradient_pos
  have b := moment_nonneg
  have r := price_cube p.le b (modeSize_nonneg k) (modeSize_nonneg (k+coordinateStep i))
    (modeSize_nonneg (k-coordinateStep i)) (t:=(n:ℝ)⁻¹)
  refine le_trans ?_ r
  have s := pow_le_pow_left₀ (norm_nonneg _) (green_bound m k) 2
  refine add_le_add (mul_le_mul_of_nonneg_right s (by positivity)) ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_right s (sq_nonneg _))
    (add_le_add (green_bound m _) (green_bound m _)) (by positivity)
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.tripleWeight_nonneg
#print axioms XuGap.MagneticGrid.triple_zero
#print axioms XuGap.MagneticGrid.green_short
#print axioms XuGap.MagneticGrid.green_triple
