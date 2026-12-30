import UniformMatching

/-! The hyperplane estimate also holds on the actual orthogonal
complement of the kernel. This is a bound on the charged line. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem tested_norm (D : Op I) (w : I → ℂ) :
    tested (star D * D) w = (star (D *ᵥ w) ⬝ᵥ D *ᵥ w).re := by
  rw [Matrix.star_mulVec,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec]
  rfl

theorem gap_orthogonal (D : Op I) (u : I → ℂ) (t : ℝ) (ht : 0 < t)
    (count : Module.finrank ℂ D.mulVecLin.ker = 1)
    (gap : ∀ w, star u ⬝ᵥ w = 0 → t * (star w ⬝ᵥ w).re ≤ tested (star D * D) w)
    (w : I → ℂ) (orth : ∀ v, D *ᵥ v = 0 → star v ⬝ᵥ w = 0) :
    t * (star w ⬝ᵥ w).re ≤ (star (D *ᵥ w) ⬝ᵥ D *ᵥ w).re := by
  have : Nontrivial D.mulVecLin.ker := Module.finrank_pos_iff.mp (by omega : 0 < Module.finrank ℂ D.mulVecLin.ker)
  obtain ⟨x,hx⟩ := exists_ne (0 : D.mulVecLin.ker)
  have ne : x.val ≠ 0 := fun e => hx (Subtype.ext e)
  have ker : D *ᵥ x.val = 0 := x.property
  have nz : star u ⬝ᵥ x.val ≠ 0 := by
    intro h
    apply ne
    apply mode_separation _ u t 0 gap ht x.val _ h
    rw [← Matrix.mulVec_mulVec,ker,Matrix.mulVec_zero,Complex.ofReal_zero,zero_smul]
  let v := ((star u ⬝ᵥ w)/(star u ⬝ᵥ x.val)) • x.val
  have dv : D *ᵥ v = 0 := by unfold v; rw [Matrix.mulVec_smul,ker,smul_zero]
  have p : star u ⬝ᵥ (w-v) = 0 := by
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,div_mul_cancel₀ _ nz,sub_self]
  have q : star w ⬝ᵥ v = 0 := by rw [Matrix.star_dotProduct,orth _ dv,star_zero]
  have g := gap (w-v) p
  rw [tested_norm,Matrix.mulVec_sub,dv,sub_zero,star_sub,sub_dotProduct,dotProduct_sub,
    dotProduct_sub,orth _ dv,q,sub_zero,zero_sub,sub_neg_eq_add,Complex.add_re] at g
  exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (tested_nonneg v)) ht.le) g

theorem matching_gap {N : Side} (m : Matching) (hn : 20 ≤ N.val) (n : ℕ)
    (even : N.val = 2*n) (e : Order N) (α : Axis → ℝ) (w : LineSite N → ℂ)
    (orth : ∀ v, (firstLine N (pairedLabel m) α).overlap *ᵥ v = 0 → star v ⬝ᵥ w = 0) :
    let D := (firstLine N (pairedLabel m) α).overlap
    fluxAngle N/128 * (star w ⬝ᵥ w).re ≤ (star (D *ᵥ w) ⬝ᵥ D *ᵥ w).re := by
  obtain ⟨_,v,s,_,_⟩ := matching_seed m hn n even
  obtain ⟨u,h⟩ := scale_offset m α hn v s
  have p := angle_pos N
  apply gap_orthogonal _ u _ (by linarith) (matching_counts m hn n even e α).1 _ w orth
  intro x hx
  have g := gap_scale _ p (angle_small hn) _ (safe_at m α hn)
    (matching_square m α hn) u h x hx
  rw [ovEnergy,oriented,perm_overlap] at g
  exact g

#print axioms tested_norm
#print axioms gap_orthogonal
#print axioms matching_gap
end Actual1655.EvenFlux
