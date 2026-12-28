import Shortest

/-!
# Applying the full lifted kernel in the regulator spin frame
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

open XuGap.ActualFiniteSU2OverlapU01 (Site Config SU2 advance)
open XuGap.ActualMagneticSignedPaths (Step stepVector axisBlocks)
open XuGap.ActualMagneticPathTransport (displacement)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.NativePTransitions947 (Vec)
open XuGap.MagneticSpin947 (Spin gamma)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin)
open scoped Matrix
open XuGap.ActualNativeBandKernel (KOp)
variable {n : ℕ} [NeZero n] {A : Config n} {V : Site n → Fiber}
    {W : Fin 4 → Site n → Fiber} {C : ℝ}

def magneticRow (j : Fin 3) (u : Fin 4 → Fiber) (i : Fin 4) : Spin :=
  if i=2 then -readColor j (u i) else readColor j (u i)

def physicalSlash (j : Fin 3) (u : Fin 4 → Fiber) : Spin :=
  ∑ i : Fin 4, (asSite.symm ((gammaSpin i) *ᵥ asSite (u i j)) : Spin)

theorem gamma_frame (i : Fin 4) (u : Spin) :
    toSpin (gamma i (if i=2 then -fromSpin u else fromSpin u)) =
      asSite.symm ((gammaSpin i) *ᵥ asSite u) := by
  have h : toPhysical (fromSpin u) = asSite u := congrArg asSite (spin_cancel u)
  have g : gamma i (-fromSpin u) = -gamma i (fromSpin u) :=
    map_neg (XuGap.MagneticGammaHermitian947.gammaLI i) _
  apply asSite.injective
  rw [asSite.apply_symm_apply,←h,reflected_gamma]
  split_ifs
  · rw [g,map_neg,map_neg]
    rfl
  · rfl

theorem frame_derivative (j : Fin 3) (u : Fin 4 → Fiber) :
    toSpin (∑ i, gamma i (magneticRow j u i)) = physicalSlash j u := by
  rw [map_sum,physicalSlash]
  exact Finset.sum_congr rfl fun i _ => gamma_frame i (u i j)

omit [NeZero n] in
theorem eval_term (W : Fin 4 → Site n → Fiber) (j : Fin 3) (x : Site n) (z : Index) :
    readColor j (linearTerm W (shortest (winding z)) x) =
      (((n:ℝ)⁻¹:ℝ):ℂ) • ∑ i, (z i : ℂ) • magneticRow j (fun i => W i x) i := by
  rw [term_sum,shortest_end,←Complex.coe_smul,map_smul,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [reflected_entry,←Complex.coe_smul,map_smul,magneticRow]
  split <;> simp

def rowValue (A : Config n) (V : Site n → Fiber) (j : Fin 3) (x : Site n) (z : Index) :=
  readColor j (along A V (shortest (winding z)) x)

theorem eval_error (p : forwardAccurate A V W C) (hc : 0 ≤ C)
    (j : Fin 3) (x : Site n) (z : Index) :
    ‖rowValue A V j x z - (readColor j (V x) + (((n:ℝ)⁻¹:ℝ):ℂ) •
      ∑ i, (z i : ℂ) • magneticRow j (fun i => W i x) i)‖ ≤
      2*C*(n:ℝ)⁻¹^2*(1+indexLength z)^2 := by
  rw [rowValue,←eval_term,←map_add,←map_sub,←sub_sub]
  refine (readColor_norm _ _).trans ((path_error p hc _ _).trans ?_)
  rw [shortest_length,reflected_length]
  have d : 0 ≤ indexLength z := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ d (by linarith) _) (by positivity)

def wordRow (k : ℕ) (A : Config n) (V : Site n → Fiber) (j : Fin 3) (x : Site n) : Spin :=
  toSpin (∑' z, KOp k z (rowValue A V j x z))

theorem word_estimate (p : forwardAccurate A V W C) (hc : 0 ≤ C)
    (k : ℕ) (j : Fin 3) (x : Site n) :
    Summable (fun z => KOp k z (rowValue A V j x z)) ∧
    ‖wordRow k A V j x - ((((n:ℝ)⁻¹:ℝ):ℂ)/2) • physicalSlash j (fun i => W i x)‖ ≤
      2*C*(n:ℝ)⁻¹^2*secondMoment := by
  rw [wordRow,←frame_derivative,←map_smul,←map_sub,toSpin.norm_map]
  exact apply_transport k _ _ _ _ (by positivity) (eval_error p hc j x)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.gamma_frame
#print axioms XuGap.MagneticGrid.frame_derivative
#print axioms XuGap.MagneticGrid.eval_term
#print axioms XuGap.MagneticGrid.eval_error
#print axioms XuGap.MagneticGrid.word_estimate
