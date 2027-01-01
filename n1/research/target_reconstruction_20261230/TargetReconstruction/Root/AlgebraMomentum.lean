import TargetReconstruction.Root.AlgebraCore
import TargetReconstruction.Root.AlgebraTranslate
import TargetReconstruction.WickClause.Words

set_option linter.unusedSectionVars false

namespace TargetReconstruction.Algebra
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}

/-- The inner product rule needs only continuity of the first vector and one weak derivative. -/
theorem product {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {u v : ℝ → H} {w : H} {z : ℂ} (hu : ContinuousAt u 0)
    (hz : HasDerivAt (fun t => ⟪u t, v 0⟫_ℂ) z 0) (hv : HasDerivAt v w 0) :
    HasDerivAt (fun t => ⟪u t, v t⟫_ℂ) (z + ⟪u 0,w⟫_ℂ) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hz hv ⊢
  simp only [zero_add] at hz hv ⊢
  refine (hz.add ((hu.tendsto.mono_left nhdsWithin_le_nhds).inner (𝕜 := ℂ) hv)).congr fun t => ?_
  rw [← Complex.coe_smul t⁻¹ (v t - v 0),inner_smul_right,← Complex.real_smul,inner_sub_right,← smul_add]
  congr 1
  abel

/-- Coordinate directions of spacetime. -/
abbrev dir (μ : Fin 4) : Space := EuclideanSpace.single μ 1

/-- The translation orbit in one direction. -/
def orbit (T : Theory V) (μ : Fin 4) (x : T.H) (t : ℝ) :=
  T.poincare (t • dir μ) 1 x

/-- Translation covariance identifies the weak orbit with a product of two varying vectors. -/
theorem translate (W : Wightman o T) (μ : Fin 4) (v : V) (f g : Test)
    (hg : ∀ x, g x = conj (f x)) (ψ χ : T.domain) (t : ℝ) :
    ⟪(ψ:T.H), orbit T μ (T.field v f χ) t⟫_ℂ =
    ⟪(T.field (o.star v) (shift (dir μ) g t) ψ : T.H), orbit T μ χ t⟫_ℂ := by
  let a := t • dir μ
  let x : T.domain := ⟨_,W.poincare_domain a 1 χ χ.property⟩
  have hc : IsConj 1 1 := by unfold IsConj; ext i j; simp [Matrix.one_apply,apply_ite]
  have h := W.covariant a 1 1 v f (shift (dir μ) f t) χ x hc
    (fun u => by simp [Wick.lorentz_one,shift,Scaling.tr_apply,a]) rfl
  have e : o.rot (1,1) v = v := by
    change o.rot 1 v = v
    rw [map_one]; rfl
  rw [e] at h
  change ⟪(ψ:T.H), T.poincare a 1 (T.field v f χ)⟫_ℂ = ⟪_,(x:T.H)⟫_ℂ
  rw [h,adj W v (shift (dir μ) f t) _ (fun u => hg (u-a))]

/-- Momentum obeys the translation commutator as a matrix element on the domain. -/
theorem comm (W : Wightman o T) (μ : Fin 4) (v : V) (f g : Test)
    (hg : ∀ x, g x = conj (f x)) (ψ χ : T.domain) :
    ⟪(ψ:T.H),T.momentum μ (T.field v f χ)⟫_ℂ =
    ⟪(T.field (o.star v) g ψ : T.H), T.momentum μ χ⟫_ℂ +
      I * ⟪(ψ:T.H),T.field v (grad (dir μ) f) χ⟫_ℂ := by
  let u := fun t => (T.field (o.star v) (shift (dir μ) g t) ψ : T.H)
  have hu : u 0 = T.field (o.star v) g ψ := by simp [u]
  have hx : orbit T μ χ 0 = χ := by simp [orbit,W.poincare_one]
  have hc : ContinuousAt u 0 := by
    rw [ContinuousAt,hu]
    exact field_cont W _ _ _ _
  have hd : HasDerivAt (fun t => ⟪u t,orbit T μ χ 0⟫_ℂ)
      (-⟪(ψ:T.H),T.field v (grad (dir μ) f) χ⟫_ℂ) 0 := by
    have h := shift_deriv (test W v ψ χ) (dir μ) f 0
    rw [shift_zero] at h
    refine h.congr_of_eventuallyEq (.of_forall fun t => ?_)
    rw [hx]
    exact adj W _ (shift (dir μ) f t) _ (fun x => hg (x - t • dir μ)) _ _
  have hd' (x : T.domain) : HasDerivAt (orbit T μ x) (deriv (orbit T μ x) 0) 0 :=
    (W.momentum_domain μ _ x.property).hasDerivAt
  have h₁ := product hc hd (hd' χ)
  rw [hu] at h₁
  have h₂ := (hasDerivAt_const (0:ℝ) (ψ:T.H)).inner ℂ (hd' (T.field v f χ))
  rw [inner_zero_left,add_zero] at h₂
  have he := h₂.unique (h₁.congr_of_eventuallyEq (.of_forall (translate W μ v f g hg ψ χ)))
  change ⟪(ψ:T.H),-I • deriv (orbit T μ (T.field v f χ)) 0⟫_ℂ =
    ⟪_, -I • deriv (orbit T μ χ) 0⟫_ℂ + _
  rw [inner_smul_right,inner_smul_right,he]
  ring

/-- The domain derivatives are complex linear in the initial vector. -/
def mom (W : Wightman o T) (μ : Fin 4) : Core T →ₗ[ℂ] T.H where
  toFun x := T.momentum μ (ev T x)
  map_add' x y := by
    have h := (W.momentum_domain μ _ x.val.property).hasDerivAt.add
      (W.momentum_domain μ _ y.val.property).hasDerivAt
    unfold Theory.momentum
    rw [map_add]
    simp only [map_add]
    exact (congrArg (fun z : T.H => -I • z) h.deriv).trans (smul_add _ _ _)
  map_smul' c x := by
    have h := (W.momentum_domain μ _ x.val.property).hasDerivAt.const_smul c
    unfold Theory.momentum
    simp only [map_smul,RingHom.id_apply]
    exact (congrArg (fun z : T.H => -I • z) h.deriv).trans (smul_comm _ _ _)

/-- The spin matrix combination of momenta on the word span. -/
def total (W : Wightman o T) (α β : Fin 2) : Core T →ₗ[ℂ] T.H :=
  (2:ℂ) • ∑ μ, sigma μ α β • mom W μ

/-- The vacuum has zero momentum. -/
theorem total_zero (W : Wightman o T) (α β : Fin 2) : total W α β (vac W) = 0 := by
  have h (μ : Fin 4) : mom W μ (vac W) = 0 := by
    change T.momentum μ T.vacuum = 0
    simp [Theory.momentum,W.vacuum_invariant]
  simp [total,LinearMap.sum_apply,h]

/-- The matrix element of the combined momentum has the required normalization. -/
theorem total_inner (W : Wightman o T) (α β : Fin 2) (u : T.H) (x : Core T) :
    ⟪u,total W α β x⟫_ℂ = 2 * ∑ μ, sigma μ α β * ⟪u,T.momentum μ (ev T x)⟫_ℂ := by
  simp only [total,LinearMap.smul_apply,LinearMap.sum_apply,inner_smul_right,inner_sum]
  rfl

end
end TargetReconstruction.Algebra
