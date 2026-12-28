import LocalBounds.Continuum

/-!
# Changing energy units on the original unbounded Hamiltonian

The graph of rG has the same domain as G. The two formal adjoint
inclusions give equality with the Hilbert adjoint. Stability of the
common smooth domain implies invariance under all nonzero changes of
units, even for the powers of 1 + G used by Continuum.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose Continuum
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 4700

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e r : ℝ}
local notation "OpH" => H →L[ℂ] H

theorem Compose.scale_self_adjoint {G : H →ₗ.[ℂ] H} (hg : IsSelfAdjoint G)
    (hr : 0 < r) : IsSelfAdjoint ((r:ℂ) • G) := by
  let A := (r:ℂ) • G
  have d : Dense (A.domain : Set H) := hg.dense_domain
  have ha := LinearPMap.adjoint_isFormalAdjoint hg.dense_domain
  rw [show G.adjoint = G from hg] at ha
  have symm : A.IsFormalAdjoint A := by
    intro x y
    change ⟪(r:ℂ) • G x,(y:H)⟫_ℂ = ⟪(x:H),(r:ℂ) • G y⟫_ℂ
    rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal,ha x y]
  have lower : A ≤ A.adjoint := symm.le_adjoint d
  have upper : G.IsFormalAdjoint ((r:ℂ)⁻¹ • A.adjoint) := by
    intro x y
    have h := (LinearPMap.adjoint_isFormalAdjoint d).symm x y
    change ⟪(r:ℂ) • G x,(y:H)⟫_ℂ = ⟪(x:H),A.adjoint y⟫_ℂ at h
    change ⟪G x,(y:H)⟫_ℂ = ⟪(x:H),(r:ℂ)⁻¹ • A.adjoint y⟫_ℂ
    rw [inner_smul_right,← h,inner_smul_left,Complex.conj_ofReal,
      inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hr.ne')]
  have hi := upper.le_adjoint hg.dense_domain
  rw [show G.adjoint = G from hg] at hi
  exact (LinearPMap.eq_of_le_of_domain_eq lower (le_antisymm lower.1 hi.1)).symm

omit [CompleteSpace H] in
theorem Compose.smooth_scale_inclusion (G : H →ₗ.[ℂ] H) (c : ℂ) :
    Hamiltonian.smooth G ≤ Hamiltonian.smooth (c • G) := by
  intro x hx
  apply (Hamiltonian.smooth_iff _ _).mpr
  intro n
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
    rw [powerDomain]
    let u : Hamiltonian.smooth G := ⟨x,hx⟩
    refine ⟨Hamiltonian.in_domain G hx,ih ?_⟩
    exact (Hamiltonian.smooth G).add_mem hx
      ((Hamiltonian.smooth G).smul_mem c (Hamiltonian.stable G u))

omit [CompleteSpace H] in
theorem Compose.smooth_scale (G : H →ₗ.[ℂ] H) {c : ℂ} (hc : c ≠ 0) :
    Hamiltonian.smooth (c • G) = Hamiltonian.smooth G := by
  refine le_antisymm ?_ (smooth_scale_inclusion G c)
  have h := smooth_scale_inclusion (c • G) c⁻¹
  rwa [smul_smul,inv_mul_cancel₀ hc,one_smul] at h

theorem Compose.scale_domain (s : Sector D) (hr : 0 < r) (x : H) :
    x ∈ D ↔ ∀ n, powerDomain ((r:ℂ) • s.G) n x := by
  rw [← Hamiltonian.smooth_iff,smooth_scale _ (Complex.ofReal_ne_zero.mpr hr.ne'),
    Hamiltonian.smooth_iff]
  exact s.smooth x

#print axioms XuGap.Compose.scale_self_adjoint
#print axioms XuGap.Compose.smooth_scale_inclusion
#print axioms XuGap.Compose.smooth_scale
#print axioms XuGap.Compose.scale_domain
end XuGap
