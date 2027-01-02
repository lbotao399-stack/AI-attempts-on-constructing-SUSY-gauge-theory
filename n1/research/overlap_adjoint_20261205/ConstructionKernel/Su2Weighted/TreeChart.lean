import Su2Weighted.Route

/-! Ordered complex products and rectangular averages in the same cell coordinates. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

theorem word_norm (Z : Links n) (h : ∀ e, ‖Z e‖ ≤ 2) (L : List (Link n)) :
    ‖word Z L‖ ≤ (2:ℝ)^L.length := by
  induction L with
  | nil => simp [word]
  | cons e L ih =>
    rw [show word Z (e::L) = Z e * word Z L by simp [word],List.length_cons,pow_succ']
    exact (norm_mul_le _ _).trans (mul_le_mul (h e) ih (norm_nonneg _) (by norm_num))

theorem word_delta (Z W : Links n) (hz : ∀ e, ‖Z e‖ ≤ 2) (hw : ∀ e, ‖W e‖ ≤ 2)
    (L : List (Link n)) :
    ‖word Z L - word W L‖ ≤ (L.length:ℝ) * 2^L.length * ‖Z-W‖ := by
  induction L with
  | nil => simp [word]
  | cons e L ih =>
    rw [show word Z (e::L) = Z e * word Z L by simp [word],
      show word W (e::L) = W e * word W L by simp [word],List.length_cons,Nat.cast_succ,pow_succ]
    apply (product_change _ _ _ _).trans
    refine (add_le_add
      (mul_le_mul (link_distance Z W e) (word_norm _ hz L) (norm_nonneg _) (norm_nonneg _))
      (mul_le_mul (hw e) ih (norm_nonneg _) (by norm_num))).trans ?_
    linarith [mul_nonneg (show 0 ≤ (2:ℝ)^L.length by positivity) (norm_nonneg (Z-W))]

def branch (Z : Links (n*3)) (y : Site (n*3)) :=
  word Z (route ((cells n).symm y).1 ((cells n).symm y).2)

def transportMatrix (Z : Links (n*3)) : Op (n*3) :=
  blockShift (Equiv.refl _) (fun y => fiberColor (branch Z y))

def avg (Z : Links (n*3)) := collapse n * transportMatrix Z

theorem avg_actual (U : Config (n*3)) : avg (actual U) = average U := by
  unfold avg average
  congr 1
  simp only [transportMatrix,branch,word_actual]
  rfl

theorem branch_delta (Z W : Links (n*3)) (hz : ∀ e, ‖Z e‖ ≤ 2)
    (hw : ∀ e, ‖W e‖ ≤ 2) (y : Site (n*3)) :
    ‖branch Z y - branch W y‖ ≤ 2048 * ‖Z-W‖ := by
  let L := route ((cells n).symm y).1 ((cells n).symm y).2
  have hl : L.length ≤ 8 := route_length _ _
  apply (word_delta Z W hz hw L).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have ha : (L.length:ℝ) ≤ 8 := by exact_mod_cast hl
  exact (mul_le_mul ha (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hl)
    (by positivity) (by norm_num)).trans (by norm_num)

theorem avg_delta [NeZero n] (Z W : Links (n*3)) (hz : ∀ e, ‖Z e‖ ≤ 2)
    (hw : ∀ e, ‖W e‖ ≤ 2) : ‖avg Z - avg W‖ ≤ 2048 * ‖Z-W‖ := by
  have hc : ‖collapse n‖ = 1 := by
    have he := Matrix.l2_opNorm_conjTranspose_mul_self (collapse n)ᴴ
    rw [Matrix.conjTranspose_conjTranspose,Matrix.l2_opNorm_conjTranspose,collapse_real,
      collapse_orthogonal,norm_one] at he
    nlinarith [norm_nonneg (collapse n)]
  rw [avg,avg,← Matrix.mul_sub]
  apply (Matrix.l2_opNorm_mul _ _).trans
  rw [hc,one_mul,transportMatrix,transportMatrix,blockShift_sub]
  apply blockShift_norm_le _ _ _ (by positivity)
  intro y
  rw [← fiberColor_sub]
  exact (fiberColor_norm_le _).trans (branch_delta Z W hz hw y)

end XuGap.Su2Construction.Weighted
end
