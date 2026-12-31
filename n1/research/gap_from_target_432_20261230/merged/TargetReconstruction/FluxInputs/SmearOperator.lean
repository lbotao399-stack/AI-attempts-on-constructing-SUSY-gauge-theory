import TargetReconstruction.FluxInputs.SmearLimits

namespace TargetReconstruction.Flux.Smear
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors Recon
open scoped Topology InnerProductSpace ComplexConjugate
noncomputable section

variable {T : Theory} {κ : ℝ → Test} {A : ∀ k, (Fin k → T.L) → Z k → T.U.smooth}
  (c : Recon.Core T) (hk : IsHeat κ) (a : PointField T κ A)
  (total : LocalCore.Total T.U T.localVectors)

include c hk a total

/-- Separation also works when the test vectors are on the left. -/
theorem separate_right (x y : T.U.smooth)
    (h : ∀ k V z, z ∈ tubeP k → ⟪(A k V z : T.H),(x:T.H)⟫_ℂ = ⟪(A k V z : T.H),(y:T.H)⟫_ℂ) :
    x = y := by
  refine separate c hk a total x y fun k V z hz => ?_
  rw [← inner_conj_symm, h k V z hz, inner_conj_symm]

/-- The adjoint field laws extend the three-term identity from point vectors to all smooth vectors. -/
theorem extend (J P Q R : T.L) (h f : Test)
    (onPoints : ∀ k m (l : Fin k → T.L) (r : Fin m → T.L), ∀ z ∈ tubeP k, ∀ w ∈ tubeP m,
      ⟪(A k l z : T.H),(T.field J h (T.field P f (A m r w)) : T.H)⟫_ℂ -
      ⟪(A k l z : T.H),(T.field Q f (T.field J h (A m r w)) : T.H)⟫_ℂ -
      ⟪(A k l z : T.H),(T.field R f (A m r w) : T.H)⟫_ℂ = 0)
    (ψ : T.U.smooth) :
    T.field J h (T.field P f ψ) - T.field Q f (T.field J h ψ) = T.field R f ψ := by
  have first (m r w) (hw : w ∈ tubeP m) :
      T.field J h (T.field P f (A m r w)) - T.field Q f (T.field J h (A m r w)) =
        T.field R f (A m r w) := by
    refine separate_right c hk a total _ _ fun k l z hz => ?_
    rw [Submodule.coe_sub, inner_sub_right]
    exact sub_eq_zero.mp (onPoints k m l r z hz w hw)
  let adj (B : T.L) (g : Test) := T.field (T.star B) (GoT.Deriv.cj g)
  have st (B : T.L) (g : Test) (x y : T.U.smooth) :
      ⟪(x:T.H),(T.field B g y : T.H)⟫_ℂ = ⟪(adj B g x : T.H),(y:T.H)⟫_ℂ :=
    c.laws.field_star B g _ (GoT.Deriv.cj_apply g) y x
  have dual (x : T.U.smooth) :
      adj P f (adj J h x) - adj J h (adj Q f x) = adj R f x := by
    refine separate c hk a total _ _ fun m r w hw => ?_
    rw [Submodule.coe_sub, inner_sub_left, ← st, ← st, ← st, ← st, ← st, ← inner_sub_right,
      ← Submodule.coe_sub, first m r w hw]
  refine separate_right c hk a total _ _ fun k l z _ => ?_
  rw [Submodule.coe_sub, inner_sub_right, st, st, st, st, st, ← inner_sub_left,
    ← Submodule.coe_sub, dual]

end
end TargetReconstruction.Flux.Smear
