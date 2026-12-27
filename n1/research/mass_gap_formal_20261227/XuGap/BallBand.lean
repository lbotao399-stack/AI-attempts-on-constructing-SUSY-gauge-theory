import XuGap.BallTransfer

/-!
# Spatial transfer decay for the actual odd variation
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {N S : Module.End ℂ D} {Γ Q A B : Module.End ℂ D} {G : Superalgebra D}
    {P : ℝ → H →L[ℂ] H} {e : ℝ} {z : ℂ} {r : EnergyCut (G.P 0) P} {he : 0 < e}
    [CompleteSpace H] {R : ℝ} {f : ContDiffBump (0 : ℝ)}
    (a : BallFamily G Γ f R)
    {U : Momentum → H →L[ℂ] H} {w : ℂ}

/-- Translation laws of the centered even operator in the band.
The time variance in nullChart is that of the Pauli contraction. -/
structure BallBand (G : Superalgebra D) (r : EnergyCut (G.P 0) P) (he : 0 < e)
    (U : Momentum → H →L[ℂ] H) where
  transfer : TransferBand e U
  regular : RegularBand U
  reduces : ∀ (z : ℂ), ‖z‖ ≤ 1 → ∀ x Y,
    transfer.shift x (bandAct (G.realCut r he.le z) false Y) =
    bandAct (G.realCut r he.le z) false (transfer.shift x Y)
  generator : ℂ → H →L[ℂ] H
  action : ∀ z v, generator z v = (2:ℂ) • (G.nullP z (r.core he.le v) : H)
  direction : ∀ z, ‖z‖ ≤ 1 → ∀ x, HasLineDerivAt ℝ U
    (translationAction (generator z) (U x)) x ((2:ℝ) • nullChart z)

variable {τ : ℝ}

omit [CompleteSpace H] in
theorem BallBand.square (b : BallBand G r he U) (z : ℂ) :
    G.realCut r he.le z * G.realCut r he.le z +
    G.realCut r he.le z * G.realCut r he.le z = (2 : ℂ) • b.generator z := by
  have h : G.realCut r he.le z * G.realCut r he.le z = b.generator z :=
    ContinuousLinearMap.ext (fun x => (G.cut_square r he.le z x).trans (b.action _ x).symm)
  rw [h,two_smul ℂ]

theorem BallFamily.shell (hu : e ≤ 1) (hz : ‖z‖ ≤ 1) (h : a.realizes r he U w)
    (b : BallBand G r he U) (ht : 0 < τ) {d : 𝓢(Momentum, ℂ)}
    (hd : ∀ k, d k ≠ 0 → ‖k‖ ≤ 8) :
    ‖shellRead d τ (fun x => bandAct (G.realCut r he.le z) false (U x))‖ ≤
      oddPatchCost d (ballConstant R f) 8 * τ^((3:ℝ)/2) := by
  have g := b.transfer.through _ (b.reduces z hz)
  have hm := b.regular.act (G.realCut r he.le z) false
  refine (g.spatial_bound hm ht (by norm_num : (0:ℝ)<8) hd).trans ?_
  refine (mul_le_mul_of_nonneg_left (a.project hu hz h b.regular
    (boost_widths_pos zero_lt_one (by positivity : 0 < 8*τ))) (shellCost_nonneg d)).trans_eq ?_
  have q := boost_volume zero_lt_one (by positivity : 0 < 8*τ) 0
  rw [Real.one_rpow,Real.one_rpow,one_mul,one_mul,div_one,Real.mul_rpow (by norm_num) ht.le] at q
  rw [q,oddPatchCost]
  ring

theorem BallFamily.patch (hu : e ≤ 1) (hz : ‖z‖ ≤ 1) (h : a.realizes r he U w)
    (b : BallBand G r he U) (ht : 0 < τ) {d g : 𝓢(Momentum, ℂ)}
    (hd : ∀ k, d k ≠ 0 → ‖k‖ ≤ 8)
    (hg : ∀ k, d k * (⟪k,(2:ℝ) • nullChart z⟫_ℝ : ℂ) = g k) :
    ‖shellRead g τ U‖ ≤ 16 * oddPatchCost d (ballConstant R f) 8 * e * √(τ/e) := by
  have m := b.square z
  have k := a.shell hu hz h b ht hd
  have l := G.real_cut_bound r he.le hz
  have j := rotated_norm (G.realCut r he.le z)
    (shellRead d τ (fun x => bandAct (G.realCut r he.le z) false (U x))) true
  have w' := j.trans (mul_le_mul (mul_le_mul_of_nonneg_left l (by norm_num : (0:ℝ) ≤ 2))
    k (norm_nonneg _) (by positivity))
  have v := b.regular.read_mixed m d τ
  rw [← two_smul ℂ] at v
  have n := (smul_right_inj (by norm_num : (2:ℂ) ≠ 0)).mp v
  change ‖bandAct _ true _‖ ≤ _ at w'
  rw [← n,shell_derivative_norm b.regular (b.regular.derivative m) (b.direction z hz) ht hg] at w'
  have y := even_power he ht (oddPatchCost d (ballConstant R f) 8) 0
  rw [show (0:ℝ)+1/2+1 = 3/2 by norm_num,mul_assoc (oddPatchCost _ _ _),← Real.mul_rpow he.le (div_pos ht he).le,
    mul_div_cancel₀ _ he.ne',zero_add,Real.rpow_one] at y
  apply le_of_mul_le_mul_left _ ht
  linarith

#print axioms XuGap.BallBand.square
#print axioms XuGap.BallFamily.shell
#print axioms XuGap.BallFamily.patch

end XuGap
