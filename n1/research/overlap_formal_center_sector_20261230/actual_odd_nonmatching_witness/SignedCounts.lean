import SignedOffset
import TriangleWitness

/-! Transfer exactly two properties of the charged overlap. A change of
variables for the family of gauge integrations is neither used nor implied. -/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {I : Type} [Fintype I] [DecidableEq I]

def Nine (W : WilsonFrame I) : Prop := (9/10:ℝ) • (1:Op I) ≤ W.H * W.H

theorem nine_transport (W V : WilsonFrame I) (X : Op I) (unit : X ∈ unitary _)
    (hop : W.H * X = X * V.H) (b : Nine V) : Nine W := by
  unfold Nine at b
  have g := star_right_conjugate_le_conjugate b X
  rw [Matrix.mul_smul,mul_one,Matrix.smul_mul,unit.2,← mul_assoc X V.H,← hop,
    mul_assoc W.H X,← hop,← mul_assoc W.H W.H,mul_assoc,unit.2,mul_one] at g
  exact g

theorem nine_margin (W : WilsonFrame I) (b θ : ℝ) (hp : 0 < θ)
    (hu : b*θ ≤ 1/10) (B : Op I) (pos : 0 ≤ B)
    (sq : (1-b*θ) • (1:Op I) + θ • B ≤ W.H*W.H) : Nine W :=
  le_trans (smul_le_smul_of_nonneg_right (by linarith : 9/10 ≤ 1-b*θ) zero_le_one)
    ((le_add_of_nonneg_right (smul_nonneg hp.le pos)).trans sq)

theorem rank_unit (D E X : Op I) (u : X ∈ unitary _) (h : D * X = X * E) :
    Module.finrank ℂ D.mulVecLin.ker = Module.finrank ℂ E.mulVecLin.ker := by
  have det : IsUnit X.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Unitary.isUnit_coe (U:=⟨X,u⟩))
  have eq := congrArg Matrix.rank h
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ det,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ det] at eq
  have a := LinearMap.finrank_range_add_finrank_ker D.mulVecLin
  have b := LinearMap.finrank_range_add_finrank_ker E.mulVecLin
  rw [← Matrix.rank,eq] at a
  rw [← Matrix.rank] at b
  exact Nat.add_left_cancel (a.trans b.symm)

variable {N : Side}

theorem frame_index (l c : Label) (hn : 20 ≤ N.val) (α δ : Axis → ℝ)
    (tr : lineTrace (N:=N) (angle l α) (0,0) = lineTrace (N:=N) (angle c δ) (0,0)) :
    chargedIndex N l α = chargedIndex N c δ := by
  rw [line_trace_index _ (magnetic_cap N l α hn),
    line_trace_index _ (magnetic_cap N c δ hn)] at tr
  exact Int.cast_injective (α:=ℂ) tr

theorem signed_transfer (hn : 20 ≤ N.val) (n : ℕ) (even : N.val = 2*n)
    (l : Label) (odd : fluxParity l = true) (nm : ∀ m, l ≠ pairedLabel m)
    (nk : l ≠ (true,true,true,true,true,true)) (α : Axis → ℝ) :
    let c := shearCanonical l
    let δ := moveAlpha (shearPerm l) (shearSign l) α
    Nine (firstLine N l α) ∧ chargedIndex N l α = chargedIndex N c δ ∧
      chargedCount N l α = chargedCount N c δ := by
  let c := shearCanonical l
  let δ := moveAlpha (shearPerm l) (shearSign l) α
  let W := firstLine N l α
  let V := firstLine N c δ
  obtain ⟨hc,lift⟩ := shear_forms l odd nm nk
  obtain ⟨X,u,hop,ch⟩ := signed_intertwiner N n even l c _ _ hc (shear_positive_perm l) lift α
  have nine : Nine V := by
    unfold V c
    rcases hc with r | r <;> rw [r]
    · exact nine_margin _ (306/100) _ (angle_pos N) (by linarith [angle_small hn])
        _ (both_range _).1 (path_square hn δ)
    exact nine_margin _ (408/100) _ (angle_pos N) (by linarith [angle_small hn])
      _ (triangle_range _).1 (triangle_energy hn δ)
  have base : (4/5:ℝ) • (1:Op (LineSite N)) ≤ V.H*V.H :=
    le_trans (smul_le_smul_of_nonneg_right (by norm_num : (4/5:ℝ) ≤ 9/10) zero_le_one) nine
  obtain ⟨lower,tr⟩ := pencil_unitary W V X u hop ch base
  exact ⟨nine_transport W V X u hop nine,frame_index l c hn α δ tr,
    rank_unit _ _ _ u (across_overlap W V X (pencil_safe W lower) (pencil_safe V base) hop ch)⟩

#print axioms nine_transport
#print axioms nine_margin
#print axioms rank_unit
#print axioms frame_index
#print axioms signed_transfer
end Actual1655.EvenFlux
