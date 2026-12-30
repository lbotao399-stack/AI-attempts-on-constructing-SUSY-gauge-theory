import KDiffPencil
import SignedCounts
import KSpinSelector
import KSiteEquiv

/-! The special offset cancels the central power of the noncommuting
shear. Only its signed index is propagated from this offset to all others. -/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {N : Side}

theorem full_switch (hn : 20 ≤ N.val) (α : Axis → ℝ) :
    let W := firstLine N fullLabel α
    Switch (star (W.T 1)) (W.T 2) (1/60) := by
  let W := firstLine N fullLabel α
  have q : thetaQ (fluxAngle N) = cartanPhase (strength N) (0,0) := by
    simp [thetaQ,fluxAngle,cartanPhase]
  have h : ‖thetaQ (fluxAngle N) - 1‖ ≤ 1/60 := by
    rw [q]
    apply (cartan_phase_chord _ _).trans
    rw [abs_of_pos (strength_pos N)]
    exact (angle_small hn).trans (by norm_num)
  have c : W.T 1 * W.T 2 = thetaQ (fluxAngle N) • (W.T 2 * W.T 1) :=
    (full_weyl N α).2.2.2.1
  have z : W.T 1 * W.T 2 - W.T 2 * W.T 1 =
      (thetaQ (fluxAngle N) - 1) • (W.T 2 * W.T 1) := by
    rw [c,sub_smul,one_smul]
  have u := (unitary _).mul_mem (W.shiftU 2) (W.shiftU 1)
  apply Switch.star_left _ (W.shiftU 1)
  unfold Switch
  rw [z,norm_smul,CStarRing.norm_of_mem_unitary u,mul_one]
  exact h

theorem full_nine (hn : 20 ≤ N.val) (α : Axis → ℝ) :
    Nine (firstLine N fullLabel α) :=
  nine_margin _ (612/100) _ (angle_pos N) (by linarith [angle_small hn])
    _ (full_range _).1 (full_square hn α)

theorem reduced_index (hn : 20 ≤ N.val) (n : ℕ) (even : N.val = 2*n) (e : Order N) :
    Nine (firstLine N reducedLabel 0) ∧ chargedIndex N reducedLabel 0 = -1 := by
  have odd := k_reduced_table.1
  have nm : ∀ m, reducedLabel ≠ pairedLabel m := by intro m; cases m <;> decide
  obtain ⟨margin,index,_⟩ := signed_transfer hn n even reducedLabel odd nm (by decide) 0
  refine ⟨margin,index.trans ?_⟩
  rcases (shear_forms reducedLabel odd nm (by decide)).1 with c | c <;> rw [c]
  · exact path_index hn n even e _
  exact triangle_index hn n even e _

theorem full_trace (hn : 20 ≤ N.val) (X : Op (LineSite N)) (unit : X ∈ unitary _)
    (hop : (untwist (firstLine N fullLabel (kOffset N))).H * X = X * (firstLine N reducedLabel 0).H)
    (ch : (firstLine N fullLabel (kOffset N)).chir * X = X * (firstLine N reducedLabel 0).chir)
    (nine : Nine (firstLine N reducedLabel 0)) :
    lineTrace (N:=N) (angle fullLabel (kOffset N)) (0,0) =
      lineTrace (N:=N) (angle reducedLabel 0) (0,0) := by
  let A := firstLine N fullLabel (kOffset N)
  let W := untwist A
  let V := firstLine N reducedLabel 0
  have a : Nine W := nine_transport W V X unit hop nine
  have m : (4/5:ℝ) • (1:Op (LineSite N)) ≤ V.H * V.H :=
    le_trans (smul_le_smul_of_nonneg_right (by norm_num : (4/5:ℝ) ≤ 9/10) zero_le_one) nine
  have tr := (pencil_unitary W V X unit hop ch m).2
  have lap : 1-hermPart (star (A.T 1)) = A.lap 1 := by
    rw [hermPart,star_star,add_comm]
    rfl
  have step := K_pencil W A 2 1 _ (Unitary.star_mem (A.shiftU 1)) lap (by decide) rfl rfl
    rfl (fun k h => by rw [show W = untwist A from rfl,untwist_T,if_neg h])
    (full_switch hn (kOffset N)) a (full_nine hn (kOffset N))
  exact step.symm.trans tr

theorem full_index (hn : 20 ≤ N.val) (n : ℕ) (even : N.val = 2*n) (e : Order N)
    (α : Axis → ℝ) : chargedIndex N fullLabel α = -1 := by
  obtain ⟨X,unit,hop,ch⟩ := k_equiv N n even
  obtain ⟨nine,h⟩ := reduced_index hn n even e
  have tr := full_trace hn X unit hop ch nine
  exact (charged_holonomy fullLabel e hn α (kOffset N)).trans
    ((frame_index fullLabel reducedLabel hn (kOffset N) 0 tr).trans h)

#print axioms full_switch
#print axioms full_nine
#print axioms reduced_index
#print axioms full_trace
#print axioms full_index
end Actual1655.EvenFlux
