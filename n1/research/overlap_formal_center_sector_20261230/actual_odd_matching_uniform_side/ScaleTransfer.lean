import ScaleSpin

/-! Two scalar gaps transport to the matching spin hyperplane via a
coisometric site basis. No assumption about overlap eigenvalues is required. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat Matrix
open Actual1655.Physical Actual1655.Transport
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker ComplexOrder
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem scale_plane_gaps (θ : ℝ) (hp : 0 < θ) (H : Op I) (K : Op J) (g : I → ℂ) (f : J → ℂ)
    (ng : star g ⬝ᵥ g = 1) (nf : star f ⬝ᵥ f = 1)
    (lo : (49/100*θ:ℝ) • (1:Op I) ≤ H) (lo' : (49/100*θ:ℝ) • (1:Op J) ≤ K)
    (hi : (139/100*θ:ℝ) • (1:Op I) - (90/100*θ:ℝ) • vecMulVec g (star g) ≤ H)
    (hi' : (139/100*θ:ℝ) • (1:Op J) - (90/100*θ:ℝ) • vecMulVec f (star f) ≤ K) :
    let L := H ⊗ₖ (1:Op J) + (1:Op I) ⊗ₖ K
    (98/100*θ:ℝ) • (1:Op (I × J)) ≤ L ∧
    (188/100*θ:ℝ) • (1:Op (I × J)) - (90/100*θ:ℝ) •
      vecMulVec (twoGround g f) (star (twoGround g f)) ≤ L := by
  intro L
  have a : (0:Op I) ≤ 1 := zero_le_one
  have b : (0:Op J) ≤ 1 := zero_le_one
  constructor
  · apply le_trans _ (add_le_add (gap_tensor_left lo b) (gap_tensor_right a lo'))
    rw [smul_kronecker,kronecker_smul,one_kronecker_one]
    exact le_of_eq (by module)
  have corr := smul_nonneg (by positivity : (0:ℝ) ≤ 90/100*θ)
    (gap_tensor_pos (gap_complement g ng) (gap_complement f nf))
  apply le_trans _ ((sub_le_self _ corr).trans
    (add_le_add (gap_tensor_left hi b) (gap_tensor_right a hi')))
  simp only [gap_sub_left,gap_sub_right,smul_kronecker,kronecker_smul,
    one_kronecker_one,twoGround_outer]
  exact le_of_eq (by module)

theorem scale_basis_gaps (θ : ℝ) (H : Op I) (g : I → ℂ) (B : Matrix J I ℂ) (bb : B * Bᴴ = 1)
    (lo : (98/100*θ:ℝ) • (1:Op I) ≤ H)
    (hi : (188/100*θ:ℝ) • (1:Op I) - (90/100*θ:ℝ) • Matrix.vecMulVec g (star g) ≤ H) :
    (98/100*θ:ℝ) • (1:Op J) ≤ B * H * Bᴴ ∧
      (188/100*θ:ℝ) • (1:Op J) - (90/100*θ:ℝ) •
        Matrix.vecMulVec (B *ᵥ g) (star (B *ᵥ g)) ≤ B * H * Bᴴ := by
  have a := basis_form_le B lo
  have b := basis_form_le B hi
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,bb,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec] at a b
  exact ⟨a,b⟩

theorem scale_spin_transfer (θ : ℝ) (hp : 0 < θ) (m : Matching) (H : Op I) (g : I → ℂ)
    (lo : (98/100*θ:ℝ) • (1:Op I) ≤ H)
    (hi : (188/100*θ:ℝ) • (1:Op I) - (90/100*θ:ℝ) • vecMulVec g (star g) ≤ H) :
    let L := H ⊗ₖ (1:Op ScalarSpin)
    let p := (1:Op I) ⊗ₖ matchingSelect m
    let u := twoGround g (matchingLow m)
    (98/100*θ:ℝ) • (1:Op (I × ScalarSpin)) ≤ L ∧
    (188/100*θ:ℝ) • (1:Op (I × ScalarSpin)) - (90/100*θ:ℝ) • p -
      (90/100*θ:ℝ) • (spinFactor m • vecMulVec u (star u)) ≤ L := by
  intro L p u
  have a : (0:Op I) ≤ 1 := zero_le_one
  have b : (0:Op ScalarSpin) ≤ 1 := zero_le_one
  constructor
  · simpa only [smul_kronecker,one_kronecker_one] using gap_tensor_left lo b
  have split := add_le_add (gap_tensor_left hi (matching_pick_pos m (matchingLow m)))
    (gap_tensor_left lo (matching_rest m))
  rw [← kronecker_add,add_sub_cancel] at split
  have sel : 1 - pickSpin m (matchingLow m) ≤ matchingSelect m := by
    rw [matching_select]
    exact le_add_of_nonneg_right (matching_pick_pos _ _)
  have step := smul_le_smul_of_nonneg_left (gap_tensor_right a sel)
    (by positivity : (0:ℝ) ≤ 90/100*θ)
  have bound := sub_le_sub_left step ((188/100*θ:ℝ) • (1:Op (I × ScalarSpin)))
  apply le_trans _ split
  apply le_trans (sub_le_sub bound (le_refl ((90/100*θ:ℝ) •
    (spinFactor m • vecMulVec u (star u)))))
  simp only [gap_sub_left,gap_sub_right,pickSpin,smul_kronecker,kronecker_smul,
    one_kronecker_one,twoGround_outer,u]
  exact le_of_eq (by module)

theorem scale_site (θ : ℝ) (hp : 0 < θ) {N : Side} (m : Matching) (g : Site N → ℂ)
    (lo : (98/100*θ) • (1:Op (Site N)) ≤ siteLap (angle (pairedLabel m) 0) (0,0))
    (hi : (188/100*θ) • (1:Op (Site N)) -
      (90/100*θ) • vecMulVec g (star g) ≤ siteLap (angle (pairedLabel m) 0) (0,0)) :
    ScaleTest θ (oriented N m 0) (twoGround g (matchingLow m)) := by
  intro w hw
  have lap : scalarLap (oriented N m 0) =
      siteLap (angle (pairedLabel m) 0) (0,0) ⊗ₖ (1:Op ScalarSpin) := by
    rw [oriented,scalarLap,perm_wilson,← scalarLap]
    exact line_site_lap _ _
  rw [lap,matching_selector]
  obtain ⟨a,b⟩ := scale_spin_transfer θ hp m _ g lo hi
  constructor
  · simpa only [tested_smul,tested_one] using tested_mono a w
  have z : tested (vecMulVec (twoGround g (matchingLow m))
      (star (twoGround g (matchingLow m)))) w = 0 := by
    rw [tested,Matrix.vecMulVec_mulVec,hw,MulOpposite.op_zero,zero_smul,dotProduct_zero,
      Complex.zero_re]
  simpa only [tested_sub,tested_smul,tested_one,z,mul_zero,sub_zero] using tested_mono b w

theorem scale_matching (θ : ℝ) (hp : 0 < θ) {N : Side} (m : Matching)
    (H : Op I) (K : Op J) (g : I → ℂ) (f : J → ℂ)
    (ng : star g ⬝ᵥ g = 1) (nf : star f ⬝ᵥ f = 1)
    (lo : (49/100*θ) • (1:Op I) ≤ H) (lo' : (49/100*θ) • (1:Op J) ≤ K)
    (hi : (139/100*θ) • (1:Op I) - (90/100*θ) • vecMulVec g (star g) ≤ H)
    (hi' : (139/100*θ) • (1:Op J) - (90/100*θ) • vecMulVec f (star f) ≤ K)
    (B : Matrix (Site N) (I × J) ℂ) (bb : B * Bᴴ = 1)
    (dec : siteLap (angle (pairedLabel m) 0) (0,0) * B =
      B * (H ⊗ₖ (1:Op J) + (1:Op I) ⊗ₖ K)) :
    ScaleTest θ (oriented N m 0) (twoGround (B *ᵥ twoGround g f) (matchingLow m)) := by
  obtain ⟨low,high⟩ := scale_plane_gaps θ hp H K g f ng nf lo lo' hi hi'
  have b := scale_basis_gaps θ _ _ B bb low high
  rw [← dec,Matrix.mul_assoc,bb,Matrix.mul_one] at b
  exact scale_site θ hp m _ b.1 b.2

/-- Use the stronger punctured bound without changing the chosen plane eigenvector. -/
theorem scale_relax (θ : ℝ) (hp : 0 < θ) (H : Op I) (g : I → ℂ)
    (ng : star g ⬝ᵥ g = 1) (μ : ℝ) (ground : 49/100*θ ≤ μ)
    (lo : μ • (1:Op I) ≤ H)
    (hi : (146/100*θ) • (1:Op I) - (97/100*θ) • vecMulVec g (star g) ≤ H) :
    (49/100*θ) • (1:Op I) ≤ H ∧
    (139/100*θ) • (1:Op I) - (90/100*θ) • vecMulVec g (star g) ≤ H := by
  refine ⟨(smul_le_smul_of_nonneg_right ground zero_le_one).trans lo,le_trans ?_ hi⟩
  apply sub_nonneg.mp
  refine (smul_nonneg (show (0:ℝ) ≤ 7/100*θ by positivity)
    (gap_complement g ng)).trans_eq ?_
  module

#print axioms scale_relax
#print axioms scale_plane_gaps
#print axioms scale_basis_gaps
#print axioms scale_spin_transfer
#print axioms scale_site
#print axioms scale_matching
end Actual1655.EvenFlux
