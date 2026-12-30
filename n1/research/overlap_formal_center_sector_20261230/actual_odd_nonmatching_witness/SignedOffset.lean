import SignedAxes
import TwistSigned
import ShearPerm

/-! Transport the holonomy as well as the signed shifts and spin basis.
The period identities are used only at offset zero. -/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

def moveAlpha (p : Equiv.Perm Axis) (s : Axis → Bool) (α : Axis → ℝ) (i : Axis) :=
  if s i then -α (p i) else α (p i)

def axisPhase (N : Side) (α : Axis → ℝ) (i : Axis) :=
  Complex.exp (-(α i:ℂ)/N.val*Complex.I)

theorem axis_offset (N : Side) (l : Label) (α : Axis → ℝ) (i : Axis) :
    siteHop (N:=N) (angle l α) (0,0) i =
    axisPhase N α i • siteHop (N:=N) (angle l 0) (0,0) i := by
  ext x y
  simp only [siteHop,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,angle_character _ α,
    axisPhase]
  split <;> ring

theorem signed_site_frame (N : Side) (l : Label) (p : Equiv.Perm Axis) (s : Axis → Bool)
    (α : Axis → ℝ) (i : Axis) :
    (signedAxes (firstLine N l α) p s).T i =
      (axisPhase N (moveAlpha p s α) i • signedSite N l p s i) ⊗ₖ (1:Op ScalarSpin) := by
  simp only [signedAxes,firstLine,line_site_hop,axis_offset N l α,signedSite,axisPhase,moveAlpha]
  split
  · simp only [op_star_kron,star_one,star_smul,Complex.star_def,← Complex.exp_conj,map_mul,
      map_div₀,map_neg,Complex.conj_ofReal,map_natCast,Complex.conj_I,Complex.ofReal_neg]
    congr 3
    ring
  rfl

theorem signed_intertwiner (N : Side) (n : ℕ) (even : N.val = 2*n)
    (l c : Label) (p : Equiv.Perm Axis) (s : Axis → Bool)
    (hc : c = pathLabel ∨ c = triangleLabel) (orient : SpinPositive p s)
    (lift : ∀ i j, (if s i then -1 else 1) * (if s j then -1 else 1) *
      fluxM l (p i) (p j) = fluxM c i j) (α : Axis → ℝ) :
    let W := firstLine N l α
    let V := firstLine N c (moveAlpha p s α)
    ∃ Z : Op (LineSite N), Z ∈ unitary _ ∧ W.H * Z = Z * V.H ∧
      W.chir * Z = Z * V.chir := by
  obtain ⟨X,hx,hop⟩ := signed_site N n even l c p s hc lift
  obtain ⟨Y,hy,spinor,gr⟩ := spin_iso p s orient
  let δ := moveAlpha p s α
  have h (i : Axis) : (axisPhase N δ i • signedSite N l p s i)*X =
      X*siteHop (N:=N) (angle c δ) (0,0) i := by
    rw [axis_offset N c δ,Matrix.smul_mul,hop,Matrix.mul_smul]
  have g := twist_tensor (signedAxes (firstLine N l α) p s) (firstLine N c δ)
    _ _ (signedGamma p s) gammaOp (signed_site_frame N l p s α)
    (fun i => line_site_hop _ _ i) (signed_gamma N l α p s) (fun _ => rfl)
    rfl rfl X Y hx hy h spinor gr
  rw [signed_hermitian] at g
  exact g

#print axioms axis_offset
#print axioms signed_site_frame
#print axioms signed_intertwiner
end Actual1655.EvenFlux
