import TargetReconstruction.Root.TargetDomain
import TargetReconstruction.TargetLabels.Wightman

/-! # Currents and bilinears under restriction -/

namespace TargetReconstruction.Target
open Complex Filter Paper Restrict
open scoped Topology InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {o : Ops V} {o' : Ops (Field → ℂ)} {j : (Field → ℂ) →ₗ[ℂ] V}
  {T : Theory V} {Ω : T.domain} {U : Theory (Field → ℂ)} {i : U.H →ₗᵢ[ℂ] T.H}
  {δ δstar : Fin 2 → V →ₗ[ℂ] V} {z y w : ℂ} {Q Qstar : Fin 2 → T.domain →ₗ[ℂ] T.H}

/-- The antisymmetry of field strength passes to the restricted domain. -/
lemma antisymmetric (R : Inclusion j T Ω U i) (F : FieldLaws T j δ δstar z y w)
    (ρ σ α : Fin 4) (f : Test) :
    U.field (unit (.strength ρ σ α)) f = -U.field (unit (.strength σ ρ α)) f := by
  apply LinearMap.ext
  intro ψ
  apply Subtype.ext
  apply i.injective
  rw [LinearMap.neg_apply, Submodule.coe_neg, map_neg, R.field _ _ _ (R.up ψ) rfl,
    R.field _ _ _ (R.up ψ) rfl, F.antisymmetric, LinearMap.neg_apply, Submodule.coe_neg]

/-- The target supercurrent is the field of the current label. -/
lemma supercurrent (W : Wightman o' U) (z y : ℂ) (μ α : Fin 4) (f : Test) :
    U.toTarget.supercurrent z y μ α f = U.field (current z y μ α) f := by
  apply LinearMap.ext
  intro ψ
  change _ = W.labelMap f ψ (current z y μ α)
  simp only [current, QuantumTheory.supercurrent, LinearMap.sum_apply, LinearMap.smul_apply,
    map_sum, map_smul]
  rfl

/-- The current remains conserved on the restricted domain. -/
lemma conserved (R : Inclusion j T Ω U i) (W : Wightman o' U) (F : FieldLaws T j δ δstar z y w)
    (α : Fin 4) (f : Test) (df : Fin 4 → Test) (h : IsGradient f df) :
    ∑ μ, U.toTarget.supercurrent z y μ α (df μ) = 0 := by
  simp only [supercurrent W]
  change (∑ μ, U.field (current z y μ α) (df μ)) = 0
  apply LinearMap.ext
  intro ψ
  apply Subtype.ext
  apply i.injective
  have e := LinearMap.congr_fun (F.conserved α f df h) (R.up ψ)
  simp only [LinearMap.sum_apply, LinearMap.zero_apply] at e
  simp only [LinearMap.sum_apply, LinearMap.zero_apply, Submodule.coe_sum, Submodule.coe_zero,
    map_sum, map_zero, fun v g => R.field v g ψ (R.up ψ) rfl]
  simpa only [Submodule.coe_sum, Submodule.coe_zero] using congrArg (Subtype.val : T.domain → T.H) e

/-- The embedded bilinear is even and its adjoint has the opposite chirality. -/
lemma star_par (L : TargetLabels o o' j) (u : Bool) :
    o.star (o.par (j (unit (.bilinear u)))) = j (unit (.bilinear !u)) := by
  have p : o.par (j (unit (.bilinear u))) = j (unit (.bilinear u)) :=
    (L.rot _ _).symm.trans (congrArg j (par_bilinear L.target u))
  rw [p, ← L.star]
  apply congrArg j
  unfold unit
  rw [L.target.star]
  funext m
  cases m with
  | bilinear v => cases u <;> cases v <;> simp [conjugation]
  | strength => simp [conjugation]

/-- Field matrix elements on the restricted domain agree with their embedded values. -/
lemma matrix_element (R : Inclusion j T Ω U i) (v : Field → ℂ) (f : Test) (ψ χ : U.domain) :
    ⟪(ψ : U.H), U.field v f χ⟫_ℂ =
      ⟪(R.up ψ : T.H), T.field (j v) f (R.up χ)⟫_ℂ := by
  rw [← R.up_field]
  exact (i.inner_map_map _ _).symm

/-- The varied label gives the gamma matrix combination in the transformation law. -/
lemma variation_sum (W : Wightman o' U) (α : Fin 2) (f : Test) (ψ χ : U.domain) :
    ⟪(ψ : U.H), U.field (varied α) f χ⟫_ℂ =
      ∑ ρ, ∑ σ, ∑ β, (diracGamma ρ * diracGamma σ) (Fin.castAdd 2 α) β *
        ⟪(ψ : U.H), U.field (unit (.strength ρ σ β)) f χ⟫_ℂ := by
  change ⟪(ψ : U.H), W.labelMap f χ (varied α)⟫_ℂ = _
  simp only [varied, map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul,
    inner_sum, inner_smul_right]
  rfl

/-- The charge defined by restriction has the required current matrix element limit. -/
lemma charge (R : Inclusion j T Ω U i) (hΩ : (Ω : T.H) = T.vacuum) (W : Wightman o' U)
    (C : Charges o T j δ δstar z y Q Qstar) (α : Fin 2) (h : ℕ → Test) (hh : IsChargeSequence h)
    (ψ χ : U.domain) :
    Tendsto (fun n => ⟪(ψ : U.H), (U.toTarget.supercurrent z y 3 (Fin.castAdd 2 α) (h n) χ).val⟫_ℂ)
      atTop (𝓝 ⟪(ψ : U.H), pull R (Q α) χ⟫_ℂ) := by
  rw [← i.inner_map_map (ψ : U.H) (pull R (Q α) χ), (pull_charges R hΩ C α χ).1]
  simp only [supercurrent W]
  change Tendsto (fun n => ⟪(ψ : U.H), U.field (current z y 3 (Fin.castAdd 2 α)) (h n) χ⟫_ℂ) _ _
  simp only [matrix_element R]
  exact C.charge α h hh _ (up_words R hΩ ψ) _ (up_words R hΩ χ)

/-- The two chiral commutators follow from the graded variation on words. -/
lemma transformation (R : Inclusion j T Ω U i) (hΩ : (Ω : T.H) = T.vacuum) (W : Wightman o' U)
    (L : TargetLabels o o' j) (F : FieldLaws T j δ δstar z y w) (C : Charges o T j δ δstar z y Q Qstar)
    (α : Fin 2) (u : Bool) (f g : Test) (ψ χ : U.domain) (hg : ∀ x, g x = star (f x)) :
    ⟪(ψ : U.H), pull R (Q α) (U.field (unit (.bilinear u)) f χ)⟫_ℂ -
      ⟪(U.field (unit (.bilinear !u)) g ψ : U.H), pull R (Q α) χ⟫_ℂ =
      if u then w * ∑ ρ, ∑ σ, ∑ β, (diracGamma ρ * diracGamma σ) (Fin.castAdd 2 α) β *
        ⟪(ψ : U.H), U.field (unit (.strength ρ σ β)) f χ⟫_ℂ else 0 := by
  have e := C.variation α (j (unit (.bilinear u))) f g hg _ (up_all R hΩ ψ) _ (up_all R hΩ χ)
  rw [star_par L, ← R.up_field, ← R.up_field] at e
  rw [← i.inner_map_map, ← i.inner_map_map _ (pull R (Q α) χ),
    (pull_charges R hΩ C α _).1, (pull_charges R hΩ C α χ).1]
  refine e.trans ?_
  cases u with
  | false => simp only [F.lower, LinearMap.zero_apply, Submodule.coe_zero, inner_zero_right,
      Bool.false_eq_true, if_false]
  | true =>
    rw [F.upper, LinearMap.smul_apply, Submodule.coe_smul, inner_smul_right,
      ← matrix_element R, variation_sum W, if_pos rfl]

end
end TargetReconstruction.Target
