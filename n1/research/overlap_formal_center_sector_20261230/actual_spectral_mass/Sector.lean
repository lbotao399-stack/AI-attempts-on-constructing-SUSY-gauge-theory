import Leading
import Bounds
import TraceIndex

/-! A conditional D11 interface. The residue of the finite chiral trace is
explicit input. No assignment of that residue to a flux class occurs here. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655.Physical Actual1655.Transport MeasureTheory
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Polynomial
attribute [local instance] opCStarAlgebra
namespace Actual1655.Spectral
variable {N : Side}

/-- Normality supplies the adjoint eigen-equation used by the antiunitary. -/
theorem adjoint_mode (U : Bkg N) (h : PlaqBound matter U (1/60))
    (v : Model N → ℂ) (z : ℂ) (ev : (rotated axes U).overlap *ᵥ v = z • v) :
    star (rotated axes U).overlap *ᵥ v = star z • v := by
  let A := (rotated axes U).overlap - z • (1 : Op (Model N))
  have hz : A *ᵥ v = 0 := by
    unfold A
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,ev,sub_self]
  have norm : A * star A = star A * A := by
    unfold A
    rw [star_sub,star_smul,star_one]
    simp only [mul_sub,sub_mul,Matrix.smul_mul,Matrix.mul_smul,mul_one,one_mul,
      frame_normal _ (pauli_safe U h)]
    module
  have hv : v ∈ (gramPair (star A) (star A)).mulVecLin.ker := by
    rw [LinearMap.mem_ker,Matrix.mulVecLin_apply,gramPair,star_star,norm,Matrix.add_mulVec,
      ← Matrix.mulVec_mulVec,hz,Matrix.mulVec_zero,zero_add]
  rw [gram_kernel,inf_idem,LinearMap.mem_ker,Matrix.mulVecLin_apply] at hv
  unfold A at hv
  rw [star_sub,star_smul,star_one,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec] at hv
  exact sub_eq_zero.mp hv

theorem actual_partner (U : Bkg N) (h : PlaqBound matter U (1/60))
    (v : Model N → ℂ) (z : ℂ) (ev : (rotated axes U).overlap *ᵥ v = z • v) :
    (rotated axes U).overlap *ᵥ partner v = z • partner v :=
  (kramers_mode U h v z ev (adjoint_mode U h v z ev)).1

theorem massive_gram (e : Order N) (U : Bkg N) (h : PlaqBound matter U (1/60)) (m : ℝ) :
    star (massive e U m) * massive e U m =
      (m:ℂ)^2 • (1 : Op (Slots (N.val^4))) +
        (1-(m:ℂ)^2) • (star (dir e U) * dir e U) := by
  have hd := actual_gw e U h
  rw [← actual_normal e U h] at hd
  simp only [massive,star_add,star_smul,star_sub,star_one,Complex.star_def,Complex.conj_ofReal,
    add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one]
  linear_combination (norm := module) ((m:ℂ) * (1-(m:ℂ))) • hd

def traceResidue (e : Order N) (U : Bkg N) (k : ℕ) : Prop :=
  ∃ t : ℤ, (gamma e U * (1 - dir e U)).trace = (((2 * (k : ℤ) + 4*t) : ℤ) : ℂ)

theorem residue_nullity (e : Order N) (U : Bkg N) (h : PlaqBound matter U (1/60))
    (n : ℕ) (even : N.val = 2*n) (k : ℕ) (hk : k ≤ 1) (input : traceResidue e U k) :
    ∃ j : ℕ, kernelDim U 0 = 2*(k + 2*j) := by
  obtain ⟨t,ht⟩ := input
  rw [trace_index e U h] at ht
  have eq : chiralDifference e U = 2 * (k:ℤ) + 4*t := Int.cast_injective ht
  have p := chiral_parity e U h n even
  have a := nullity U h n even
  refine ⟨zeroPairs U / 2,?_⟩
  omega

theorem residue_sign (e : Order N) (U : Bkg N) (h : PlaqBound matter U (1/60))
    (n : ℕ) (even : N.val = 2*n) (k : ℕ) (hk : k ≤ 1) (input : traceResidue e U k) (m : ℂ) :
    vacuum e U (-m) = (-1 : ℂ)^k * vacuum e U m := by
  obtain ⟨j,hj⟩ := residue_nullity e U h n even k hk input
  have hd := nullity U h n even
  rw [vacuum_sign e U h n even,show zeroPairs U = k+2*j by omega,pow_add,pow_mul]
  norm_num

theorem residue_sector (β : ℝ) (b : Faces N) (sym : SymmetricFaces b)
    (n : ℕ) (even : N.val = 2*n) (e : Order N) (k : ℕ) (hk : k ≤ 1)
    (external : ∀ U ∈ tsupport (gaugeDensity β b), traceResidue e U k) :
    (∀ j : ℕ, j < k ∨ j % 2 ≠ k % 2 → (partitionPoly β b e).coeff j = 0) ∧
    (0 < ((partitionPoly β b e).coeff k).re ↔
      ∃ U ∈ tsupport (gaugeDensity β b), kernelDim U 0 = 2*k) ∧
    (∀ U ∈ tsupport (gaugeDensity β b), ∀ m : ℝ, 0 ≤ m → m ≤ 1 →
      0 ≤ stripped e U k m ∧ stripped e U k m ≤ 1) := by
  have p := fun U hu => residue_nullity e U (support_cap β b sym U hu)
    n even k hk (external U hu)
  refine ⟨sector_parity β b sym n even e k p,leading_iff β b sym n even e k ?_,?_⟩
  · intro U hu
    obtain ⟨j,hj⟩ := p U hu
    omega
  intro U hu m hm h1
  obtain ⟨j,hj⟩ := p U hu
  exact stripped_interval e U (support_cap β b sym U hu) n even k
    (by unfold zeroPairs; omega) m hm h1

theorem odd_reading (β : ℝ) (b : Faces N) (sym : SymmetricFaces b)
    (n : ℕ) (even : N.val = 2*n) (e : Order N)
    (external : ∀ U ∈ tsupport (gaugeDensity β b), traceResidue e U 1)
    (U : Bkg N) (hu : U ∈ tsupport (gaugeDensity β b)) (hw : kernelDim U 0 = 2) :
    partition β b e 0 = 0 ∧ ((partitionPoly β b e).coeff 1).im = 0 ∧
      0 < ((partitionPoly β b e).coeff 1).re := by
  have p := residue_sector β b sym n even e 1 le_rfl external
  rw [← partition_eval β b sym n even e,← Polynomial.coeff_zero_eq_eval_zero]
  exact ⟨p.1 0 (Or.inl (by decide)),(partition_coeff_nonnegative β b sym n even e 1).1,
    p.2.1.mpr ⟨U,hu,hw⟩⟩

#print axioms residue_nullity
#print axioms residue_sign
#print axioms residue_sector
#print axioms odd_reading
#print axioms adjoint_mode
#print axioms actual_partner
#print axioms massive_gram
end Actual1655.Spectral
