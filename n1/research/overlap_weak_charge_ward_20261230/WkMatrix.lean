import WkClaim
import GoT.Lib.Labels

/-!
# Taking a matrix limit through both slots of a graded commutator
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
open GoT GoT.Theory
namespace WeakWard
variable {T : Theory}

theorem transfer {X : ℕ → Module.End ℂ T.U.smooth}
    {Q A B B' C : Module.End ℂ T.U.smooth} (q : MatrixLimit T X Q)
    (a : ∀ v ∈ T.localVectors, A v ∈ T.localVectors)
    (b : ∀ w ∈ T.localVectors, B' w ∈ T.localVectors)
    (j : IsAdj (T := T) B B')
    (e : ∀ᶠ n in atTop, X n * A - B * X n = C) :
    ∀ v ∈ T.localVectors, ∀ w ∈ T.localVectors,
      ⟪(w : T.H), (C v : T.H)⟫_ℂ = ⟪(w : T.H), ((Q * A - B * Q) v : T.H)⟫_ℂ := by
  intro v hv w hw
  have u := (q _ (a _ hv) w hw).sub (q v hv _ (b _ hw))
  simp only [LinearMap.sub_apply,Module.End.mul_apply,Submodule.coe_sub,inner_sub_right,j]
  have e' : (fun n : ℕ => ⟪(w : T.H), (X n (A v) : T.H)⟫_ℂ -
      ⟪(B' w : T.H),(X n v : T.H)⟫_ℂ) =ᶠ[atTop] fun _ => ⟪(w : T.H), (C v : T.H)⟫_ℂ := by
    filter_upwards [e] with n hn
    rw [← hn,LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply,
      Submodule.coe_sub,inner_sub_right,j]
  rw [j]
  exact (tendsto_nhds_unique (u.congr' e') tendsto_const_nhds).symm

#print axioms WeakWard.transfer
end WeakWard
