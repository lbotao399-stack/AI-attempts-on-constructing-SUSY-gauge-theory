import AllOdd
import CompanionGap

/-! Quantitative bound on the physical first charged line at every
witness. The scale decreases like the inverse square of the side. -/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

theorem relay_positive (W V : WilsonFrame I) (sw : Safe W.H) (sv : Safe V.H)
    (X : Op I) (u : X ∈ unitary _) (hop : W.H*X=X*V.H) (ch : W.chir*X=X*V.chir)
    (t : ℝ) (g : ∀ v, V.chir *ᵥ v = v → t*(star v ⬝ᵥ v).re ≤ tested (ovEnergy V) v)
    (w : I → ℂ) (hw : W.chir *ᵥ w = w) : t*(star w ⬝ᵥ w).re ≤ tested (ovEnergy W) w := by
  have k (A B : Op I) (h : A*X=X*B) : B*star X = star X*A := by
    calc
      _ = star X * (X * B) * star X := by rw [← mul_assoc,u.1,one_mul]
      _ = _ := by rw [← h,mul_assoc,mul_assoc,u.2,mul_one]
  have d := across_overlap W V X sw sv hop ch
  have a := congrArg star (k _ _ d)
  rw [star_mul,star_mul,star_star] at a
  have e : X * ovEnergy V = ovEnergy W * X := by
    rw [ovEnergy,ovEnergy,← mul_assoc,a,mul_assoc,← d,mul_assoc]
  have v : V.chir *ᵥ (star X *ᵥ w) = star X *ᵥ w := by
    rw [Matrix.mulVec_mulVec,k _ _ ch,← Matrix.mulVec_mulVec,hw]
  have z := move_tested X u 1 1 (by simp) w
  rw [tested_one,tested_one] at z
  have y := g _ v
  rw [z,move_tested X u _ _ e] at y
  exact y

variable {N : Side}

theorem nonmatching_positive (l : Label) (odd : fluxParity l = true)
    (nm : ∀ m, l ≠ pairedLabel m) (hn : 20 ≤ N.val)
    (n : ℕ) (even : N.val = 2*n) (α : Axis → ℝ)
    (w : LineSite N → ℂ) (hw : (firstLine N l α).chir *ᵥ w = w) :
    fluxAngle N/400 * (star w ⬝ᵥ w).re ≤ tested (ovEnergy (firstLine N l α)) w := by
  by_cases nk : l = fullLabel
  · subst l
    exact full_positive_gap hn α w hw
  obtain ⟨c,p,s,hc,orient,lift⟩ := shear_permutation l odd nm nk
  obtain ⟨X,u,hop,ch⟩ := signed_intertwiner N n even l c p s hc orient lift α
  let δ := moveAlpha p s α
  apply relay_positive (firstLine N l α) (firstLine N c δ) ((magnetic_safe N l α hn).2.2 (0,0))
    ((magnetic_safe N c δ hn).2.2 (0,0)) X u hop ch _ _ w hw
  rcases hc with rfl | rfl
  · intro v hv
    linarith [path_positive_gap hn δ v hv, mul_nonneg (angle_pos N).le (tested_nonneg v)]
  exact triangle_gap_wide hn δ

theorem odd_gap (l : Label) (odd : fluxParity l = true) (hn : 20 ≤ N.val)
    (n : ℕ) (even : N.val = 2*n) (e : Order N) (α : Axis → ℝ) (w : LineSite N → ℂ)
    (orth : ∀ v, (firstLine N l α).overlap *ᵥ v = 0 → star v ⬝ᵥ w = 0) :
    let D := (firstLine N l α).overlap
    fluxAngle N/400 * (star w ⬝ᵥ w).re ≤ (star (D *ᵥ w) ⬝ᵥ D *ᵥ w).re := by
  by_cases h : ∃ m, l = pairedLabel m
  · obtain ⟨m,rfl⟩ := h
    dsimp only
    have g := matching_gap m hn n even e α w orth
    dsimp only at g
    linarith [mul_nonneg (angle_pos N).le (tested_nonneg w)]
  have r := companion_gap (firstLine N l α) ((magnetic_safe N l α hn).2.2 (0,0))
    (fluxAngle N/400) (by linarith [angle_pos N]) (by linarith [angle_small hn])
    (nonmatching_positive l odd (not_exists.mp h) hn n even α) w orth
  rw [ovEnergy,tested_norm] at r
  exact r

#print axioms relay_positive
#print axioms nonmatching_positive
#print axioms odd_gap
end Actual1655.EvenFlux
