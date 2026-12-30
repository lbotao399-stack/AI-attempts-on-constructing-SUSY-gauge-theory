import DmFactor

/-!
# Two complete dense realizations of the same kernel differ by a unique unitary
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace SectorIntegral
variable {V H K : Type} [AddCommMonoid V] [Module ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem identify (q : V →ₗ[ℂ] K) (p : V →ₗ[ℂ] H) (d : DenseRange q) (b : DenseRange p)
    (h : ∀ a a', ⟪q a,q a'⟫_ℂ = ⟪p a,p a'⟫_ℂ) :
    ∃! U : K ≃ₗᵢ[ℂ] H, ∀ a, U (q a) = p a := by
  have w (a) : ‖p a‖ = ‖q a‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_eq_re_inner (𝕜 := ℂ),norm_sq_eq_re_inner (𝕜 := ℂ),h]
  obtain ⟨B,_,v⟩ := DominatedState.factor q d p (show (0:ℝ) ≤ 1 from zero_le_one)
    (fun a => by rw [one_mul,w a])
  have n (z) : ‖B z‖ = ‖z‖ := by
    apply d.induction_on (p := fun y => ‖B y‖ = ‖y‖) z
      (isClosed_eq (by fun_prop) (by fun_prop))
    intro a
    rw [v,w]
  let L : K →ₗᵢ[ℂ] H := ⟨B.toLinearMap,n⟩
  have j : Function.Surjective L := by
    obtain ⟨C,_,t⟩ := DominatedState.factor p b q (show (0:ℝ) ≤ 1 from zero_le_one)
      (fun a => by rw [one_mul,w a])
    intro z
    refine ⟨C z,?_⟩
    apply b.induction_on (p := fun y => B (C y) = y) z
      (isClosed_eq (by fun_prop) continuous_id)
    intro a
    rw [t,v]
  let U := LinearIsometryEquiv.ofSurjective L j
  have i (a) : U (q a) = p a := v a
  refine ⟨U,i,?_⟩
  intro W e
  have t : (W : K → H) = U :=
    d.equalizer W.continuous U.continuous (funext fun a => (e a).trans (i a).symm)
  exact LinearIsometryEquiv.ext (congrFun t)

#print axioms SectorIntegral.identify
end SectorIntegral
