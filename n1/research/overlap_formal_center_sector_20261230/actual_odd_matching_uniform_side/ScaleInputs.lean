import ScaleGrading
import ScaleTransfer
import PlaneAssembly

/-! Transfer the two orbital plane intertwinings to a single spinor
satisfying both the complementary and trial bounds, with signed grading. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat Matrix
open Actual1655.Physical Actual1655.Transport
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker ComplexOrder
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

theorem twoGround_action {I J : Type} [Fintype I] [Fintype J]
    (A : Op I) (B : Op J) (g : I → ℂ) (f : J → ℂ) :
    (A ⊗ₖ B) *ᵥ twoGround g f = twoGround (A *ᵥ g) (B *ᵥ f) := by
  funext ⟨i,j⟩
  simp only [Matrix.mulVec,dotProduct,twoGround,Fintype.sum_prod_type,
    Matrix.kronecker_apply,Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem twoGround_ne {I J : Type} {g : I → ℂ} {f : J → ℂ} (hg : g ≠ 0) (hf : f ≠ 0) :
    twoGround g f ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hg
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hf
  intro e
  exact mul_ne_zero hi hj (congrFun e (i,j))

theorem scale_seed_pos {N : Side} (m : Matching)
    {I : Type} [Fintype I] [DecidableEq I] (g : I → ℂ) (ng : star g ⬝ᵥ g = 1)
    (B : Matrix (Site N) (I × I) ℂ) (bb' : Bᴴ * B = 1) :
    let v := twoGround (B *ᵥ twoGround g g) (matchingLow m)
    0 < (star v ⬝ᵥ v).re := by
  intro v
  have nz : g ≠ 0 := by intro e; rw [e,dotProduct_zero] at ng; exact zero_ne_one ng
  have ne : B *ᵥ twoGround g g ≠ 0 := by
    intro h
    have k := congrArg (fun y => Bᴴ *ᵥ y) h
    rw [Matrix.mulVec_mulVec,bb',Matrix.one_mulVec,Matrix.mulVec_zero] at k
    exact twoGround_ne nz nz k
  have nf : matchingLow m ≠ 0 := by
    intro e
    have y := congrFun e (2,0)
    cases m <;> norm_num [matchingLow,SpinIdx,Matrix.cons_val_two] at y
  have nv : v ≠ 0 := twoGround_ne ne nf
  exact (Complex.pos_iff.mp (lt_of_le_of_ne (dotProduct_star_self_nonneg v)
    (Ne.symm (mt dotProduct_star_self_eq_zero.mp nv)))).1

theorem matched_site_sum {N : Side} (m : Matching) (φ : Edge (Site N) → ℝ) (c : Slot) :
    siteLap φ c =
      planeL (siteHop φ c (axesOrder m 0)) (siteHop φ c (axesOrder m 1)) +
      planeL (siteHop φ c (axesOrder m 2)) (siteHop φ c (axesOrder m 3)) := by
  let D := fun i => 1 - (1/2:ℝ) • (siteHop φ c i + star (siteHop φ c i))
  change ∑ i, D i = D (axesOrder m 0) + D (axesOrder m 1) +
      (D (axesOrder m 2) + D (axesOrder m 3))
  rw [← Equiv.sum_comp (axesOrder m) D,Fin.sum_univ_four]
  abel

theorem matched_lap_pair {N : Side} (m : Matching) (i j : Axis) :
    lapPair (oriented N m 0) i j =
      (planeL (siteHop (angle (pairedLabel m) 0) (0,0) (axesOrder m i))
        (siteHop (angle (pairedLabel m) 0) (0,0) (axesOrder m j))) ⊗ₖ (1:Op ScalarSpin) := by
  let φ : Edge (Site N) → ℝ := angle (pairedLabel m) 0
  change (lineFrame φ (0,0)).lap (axesOrder m i) +
    (lineFrame φ (0,0)).lap (axesOrder m j) = _
  simp only [WilsonFrame.lap,line_site_hop,op_star_kron,star_one,planeL,Matrix.add_kronecker,
    gap_sub_left,Matrix.smul_kronecker,Matrix.one_kronecker_one,φ]

theorem matched_lap_mode {N : Side} (m : Matching) (i j : Axis) (u : Site N → ℂ)
    (μ : ℝ) (e : planeL (siteHop (angle (pairedLabel m) 0) (0,0) (axesOrder m i))
        (siteHop (angle (pairedLabel m) 0) (0,0) (axesOrder m j)) *ᵥ u = (μ:ℂ) • u) :
    lapPair (oriented N m 0) i j *ᵥ twoGround u (matchingLow m) =
      μ • twoGround u (matchingLow m) := by
  rw [matched_lap_pair,twoGround_action,Matrix.one_mulVec,e]
  funext x
  simp only [twoGround,Pi.smul_apply,smul_eq_mul,Complex.real_smul,mul_assoc]

theorem scale_inputs {N : Side} (m : Matching) {I : Type} [Fintype I] [DecidableEq I]
    (H : Op I) (g : I → ℂ) (μ : ℝ) (ng : star g ⬝ᵥ g = 1)
    (ev : H *ᵥ g = (μ:ℂ) • g) (ub : μ ≤ fluxAngle N/2 - (fluxAngle N)^2/64)
    (lo : (49/100*fluxAngle N) • (1:Op I) ≤ H)
    (hi : (139/100*fluxAngle N) • (1:Op I) -
      (90/100*fluxAngle N) • vecMulVec g (star g) ≤ H)
    (B : Matrix (Site N) (I × I) ℂ) (bb : B * Bᴴ = 1) (bb' : Bᴴ * B = 1)
    (left : planeL (siteHop (angle (pairedLabel m) 0) (0,0) (axesOrder m 0))
      (siteHop (angle (pairedLabel m) 0) (0,0) (axesOrder m 1)) * B = B * (H ⊗ₖ (1:Op I)))
    (right : planeL (siteHop (angle (pairedLabel m) 0) (0,0) (axesOrder m 2))
      (siteHop (angle (pairedLabel m) 0) (0,0) (axesOrder m 3)) * B = B * ((1:Op I) ⊗ₖ H)) :
    ∃ v : LineSite N → ℂ, ScaleTest (fluxAngle N) (oriented N m 0) v ∧
      PlaneVector (oriented N m 0) (fluxAngle N) μ v ∧ (oriented N m 0).chir *ᵥ v = -v := by
  let u := B *ᵥ twoGround g g
  refine ⟨twoGround u (matchingLow m),?_,?_,matchingLow_chir m u⟩
  · apply scale_matching _ (angle_pos N) m H H g g ng ng lo lo hi hi B bb
    rw [matched_site_sum m,Matrix.add_mul,left,right,Matrix.mul_add]
  refine ⟨ub,scale_seed_pos m g ng B bb',matched_lap_mode m 0 1 u μ ?_,
    matched_lap_mode m 2 3 u μ ?_,matchingLow_pair m u 0 1 (Or.inl ⟨rfl,rfl⟩),
    matchingLow_pair m u 2 3 (Or.inr ⟨rfl,rfl⟩)⟩
  · unfold u
    rw [Matrix.mulVec_mulVec,left,← Matrix.mulVec_mulVec,twoGround_action,
      Matrix.one_mulVec,ev,← Matrix.mulVec_smul]
    congr 1
    funext x
    simp only [twoGround,Pi.smul_apply,smul_eq_mul,mul_assoc]
  unfold u
  rw [Matrix.mulVec_mulVec,right,← Matrix.mulVec_mulVec,twoGround_action,
    Matrix.one_mulVec,ev,← Matrix.mulVec_smul]
  congr 1
  funext x
  simp only [twoGround,Pi.smul_apply,smul_eq_mul]
  ring

#print axioms twoGround_action
#print axioms twoGround_ne
#print axioms scale_seed_pos
#print axioms matched_site_sum
#print axioms matched_lap_pair
#print axioms matched_lap_mode
#print axioms scale_inputs
end Actual1655.EvenFlux
