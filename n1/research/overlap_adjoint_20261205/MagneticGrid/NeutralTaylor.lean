import NeutralRead

/-!
# Quantitative neutral response for the entire transported kernel
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Set Matrix
open scoped Matrix.L2OpNorm
open XuGap.NativePTransitions947 XuGap.NativePSU2947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.ActualFiniteSU2OverlapU01 (Site Config SU2 coord advance fundamental colorBasis)
open XuGap.ActualU1AdjointAlgebraU01
open XuGap.MagneticSpin947 (Spin)
open scoped ComplexConjugate
open XuGap.MagneticMixedDerivatives947 (magneticC cov pD)
open XuGap.MagneticPhysicalSeam947 (phase)
open XuGap.MagneticNegativeFlux947 (negativeC negativePhase)

open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin)
open XuGap.MagneticSpin947 (gamma)
open XuGap.MagneticGroundCover947 XuGap.MagneticGroundNull947 XuGap.MagneticGroundFrameActual947
open XuGap.MagneticDiracAnticommutator947 (D)
open XuGap.MagneticNegativeFlux947 (negativeD)
open XuGap.NativeGridStep947 (nativeSample)
open XuGap.NativeGridCells947 (corner)
open XuGap.NativeGridChargedGram947
variable {n : ℕ}

open XuGap.NativeMagneticNeutralLift947 (perturbPhi perturbPhi_ground perturbColor neutralColor)
open XuGap.ActualFiniteSU2OverlapU01 (Op)

def signal (n : ℕ) (ε : ℝ) : ℂ :=
  ((((n:ℝ)⁻¹:ℝ):ℂ)/2) * (Complex.I * (Real.sqrt 2:ℂ) * ε)

theorem response_slash (ε : ℝ) (l : Fin 2) :
    (((((n:ℝ)⁻¹:ℝ):ℂ)/2) • slash (fun i x => (n:ℝ)⁻¹^2 • covariant ε (oppositeColumn l) i
      (vertex (n:=n) x))) = signal n ε • sample n (neutralResponse l) := by
  apply PiLp.ext
  intro x
  apply PiLp.ext
  intro j
  change ((((n:ℝ)⁻¹:ℝ):ℂ)/2) • physicalSlash j
      (fun i => (n:ℝ)⁻¹^2 • covariant ε (oppositeColumn l) i (vertex x)) =
    signal n ε • ((n:ℝ)⁻¹^2 • (neutralResponse l (vertex x) j))
  have a (u : Fin 4 → Fiber) (c : ℝ) :
      physicalSlash j (fun i => c • u i) = c • physicalSlash j u := by
    simp only [physicalSlash,PiLp.smul_apply,←Complex.coe_smul,map_smul,mulVec_smul,
      ←Finset.smul_sum]
  rw [a,oppositeColumn,neutral_slash,smul_comm ((n:ℝ)⁻¹^2),smul_smul]
  rfl

theorem response_taylor (ε : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ) [NeZero n], ∀ k l,
      ‖word k (seam (reference ε n)) (asSite (sample n (oppositeColumn l))) -
        signal n ε • sample n (neutralResponse l)‖ ≤ B*(n:ℝ)⁻¹^2 := by
  choose C hc q using fun l => sampled_forward ε (opposite_test l).1 (opposite_test l).2.1
  obtain ⟨D,d⟩ := (Set.finite_range (fun l => Real.sqrt 3 * 2*C l*secondMoment)).bddAbove
  refine ⟨|D|+1,by positivity,?_⟩
  intro n _ k l
  have a := rescale_bonds (q l n) (sq_nonneg (n:ℝ)⁻¹)
  have t := word_total a (mul_nonneg (sq_nonneg _) (hc l).le) k
  simp only [Function.comp_apply] at t
  rw [response_slash ε l] at t
  have hb : Real.sqrt 3 * 2*C l*secondMoment ≤ |D|+1 :=
    (d ⟨l,rfl⟩).trans (by linarith [le_abs_self D])
  refine t.trans ?_
  exact (show Real.sqrt 3 * 2 * ((n:ℝ)⁻¹^2*C l) * secondMoment =
    Real.sqrt 3 * 2*C l*secondMoment*(n:ℝ)⁻¹^2 by ring).trans_le
    (mul_le_mul_of_nonneg_right hb (sq_nonneg _))

theorem signal_lower [NeZero n] {ε : ℝ} (he : 0 < ε) :
    ε/2 ≤ (n:ℝ)*‖signal n ε‖ := by
  have hs : 1 ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),Real.sqrt_nonneg 2]
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  simp only [signal,norm_mul,norm_div,norm_inv,abs_inv,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,
    show ‖(2:ℂ)‖=(2:ℝ) by norm_num,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n),
    abs_of_nonneg (Real.sqrt_nonneg 2),abs_of_pos he,one_mul]
  rw [show (n:ℝ)*((n:ℝ)⁻¹/2*(Real.sqrt 2*ε)) = Real.sqrt 2*ε/2 by field_simp; ring]
  nlinarith

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.response_slash
#print axioms XuGap.MagneticGrid.response_taylor
#print axioms XuGap.MagneticGrid.signal_lower
