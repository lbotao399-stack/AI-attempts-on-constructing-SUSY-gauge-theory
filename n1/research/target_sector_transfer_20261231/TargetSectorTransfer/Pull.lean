import TargetReconstruction.WardInputs.Operator

/-! Rotation of a variation from the covariance of the charge on the domain. -/

namespace TargetReconstruction.SectorTransfer
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {δ δstar : Fin 2 → Module.End ℂ V} {Q Qstar : Fin 2 → Module.End ℂ T.domain}

open Ward.Operator
open scoped Matrix

/-- Domain preimages require no extra invariance of the domain under inverse maps. -/
theorem onto (W : Wightman o T) (A : SL2) : Function.Surjective (move W 0 A) := by
  intro y
  obtain ⟨b,hb⟩ := Restrict.poincare_symm W 0 A
  refine ⟨⟨(T.poincare 0 A).symm y, by rw [hb]; exact W.poincare_domain _ _ _ y.property⟩,
    Subtype.ext ((T.poincare 0 A).apply_symm_apply y)⟩

theorem move_charge (W : Wightman o T) (D : ChargeLaws o T δ δstar Q Qstar)
    (A : SL2) (α : Fin 2) (x : T.domain) :
    move W 0 A (Q α x) = ∑ β, (A⁻¹).val α β • Q β (move W 0 A x) := by
  apply Subtype.ext
  rw [Submodule.coe_sum]
  exact D.covariant 0 A α x (move W 0 A x) rfl

/-- Pull the test back and the vector back before expanding the graded commutator. -/
theorem rotates (W : Wightman o T) (D : ChargeLaws o T δ δstar Q Qstar) :
    Ward.Rotates o T δ := by
  intro A B hB α v g
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := onto W A y
  let f := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (Restrict.lorentzEquiv A) g
  have hg : ∀ z : Space, g (0 + WithLp.toLp 2 (Paper.lorentz A *ᵥ z.ofLp)) = f z :=
    fun z => by rw [zero_add]; rfl
  rw [← move_field W 0 hB (δ α v) hg x, ← D.variation, map_sub,
    move_charge W D, move_field W 0 hB v hg, move_field W 0 hB (o.par v) hg,
    rot_par, move_charge W D, map_sum, ← Finset.sum_sub_distrib, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [map_smul, ← smul_sub, D.variation, LinearMap.smul_apply]

end
end TargetReconstruction.SectorTransfer
