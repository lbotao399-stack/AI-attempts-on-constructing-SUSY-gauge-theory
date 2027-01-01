import TargetReconstruction.Reconstruction.Nodes
import TargetReconstruction.Reconstruction.Coordinates

namespace TargetReconstruction.Donor
open Filter Complex Matrix Paper GoT LatticeGap
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

/-- The energy estimate at order zero gives continuity on each smooth vector. -/
private theorem continuous_field_test {T : GoT.Theory} (F : Fields T) (v : T.L) (χ : T.U.smooth) :
    Continuous fun f : GoT.Test => (T.field v f χ : T.H) := by
  obtain ⟨N, hN⟩ := F.field_bound v
  obtain ⟨C, s, bound⟩ := hN 0
  let p := s.sup (schwartzSeminormFamily ℂ E4 ℂ)
  have cp : Continuous p := (schwartz_withSeminorms ℂ E4 ℂ).finset_sups.continuous_seminorm s
  apply continuous_iff_continuousAt.mpr
  intro f
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have lim : Tendsto (fun g => C * p (g - f) * ‖(T.U.energy N χ : T.H)‖) (𝓝 f) (𝓝 0) := by
    simpa using (((cp.comp (continuous_id.sub (continuous_const (y := f)))).const_mul C).mul_const
      ‖(T.U.energy N χ : T.H)‖).tendsto f
  refine squeeze_zero (fun _ => norm_nonneg _) (fun g => ?_) lim
  simpa only [PoincareRep.energy, pow_zero, Module.End.one_apply, zero_add, map_sub,
    LinearMap.sub_apply, Submodule.coe_sub] using bound (g - f) χ

/-- Pulling back two tests with spacelike separated supports preserves separation. -/
private theorem spacelike_pull {f g : TargetReconstruction.Test}
    (h : ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, lorentzForm (x-y) (x-y) < 0) :
    Spacelike (pull f) (pull g) := by
  intro x hx y hy
  have hx' : toOld.symm x ∈ tsupport f := tsupport_comp_subset_preimage f toOld.symm.continuous hx
  have hy' : toOld.symm y ∈ tsupport g := tsupport_comp_subset_preimage g toOld.symm.continuous hy
  have sep : lorentzForm (toOld.symm (x-y)) (toOld.symm (x-y)) < 0 := by
    rw [map_sub]
    exact h _ hx' _ hy'
  rw [lorentzForm_self_toOld, toOld.apply_symm_apply, sub_neg] at sep
  exact sep

/-- Removing the translation from the transformed test leaves the Lorentz pullback. -/
private theorem pull_covariant (a : Space) (A : GoT.SL2) (f g : TargetReconstruction.Test)
    (h : ∀ x : Space, g (a + WithLp.toLp 2 (Paper.lorentz A *ᵥ x.ofLp)) = f x) (x : E4) :
    Deriv.tr (-toOld a) (pull g) (GoT.lorentz A x) = pull f x := by
  obtain ⟨y, rfl⟩ := toOld.surjective x
  change pull g (GoT.lorentz A (toOld y) - -toOld a) = _
  rw [sub_neg_eq_add, add_comm, ← toOld_lorentz, ← map_add, pull_toOld, pull_toOld, h]

/-- The pulled back fields satisfy the single-field and locality clauses. -/
theorem fieldCoordinates : FieldCoordinates := by
  intro V _ _ o H _ _ _ U Ω φ W old
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only [new]
  · intro v z f g ψ
    simp only [pull, map_add, map_smul]
    rfl
  · intro z v w f ψ
    rw [map_add, map_smul]
    rfl
  · intro v ψ χ
    have cp : Continuous pull :=
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ toOld.symm.toContinuousLinearEquiv).continuous
    exact continuous_const.inner (𝕜 := ℂ) ((continuous_field_test old.fields v χ).comp cp)
  · intro v f g ψ χ h
    have adj := old.fields.field_star v (pull f) (pull g) (fun x => h (toOld.symm x)) ψ χ
    have e := congrArg (conj : ℂ → ℂ) adj
    rw [inner_conj_symm, inner_conj_symm] at e
    exact e
  · intro a A B v f g ψ χ hc hfg hχ
    let t := Deriv.tr (-toOld a) (pull g)
    let η : U.smooth := ⟨U.lor A ψ, PoincareRep.lor_mem ψ.2 A⟩
    have ht (x : E4) : pull g (x + toOld a) = t x := by
      change _ = pull g (x - -toOld a)
      rw [sub_neg_eq_add]
    have e : (⟨U.trans (toOld a) η, PoincareRep.trans_mem η.2 (toOld a)⟩ : U.smooth) = χ :=
      Subtype.ext hχ
    change U.trans (toOld a) (U.lor A (φ v (pull f) ψ)) = (φ (o.rot (A,B) v) (pull g) χ : H)
    rw [old.covariant v A B (pull f) t hc (pull_covariant a A f g hfg)]
    exact (old.fields.field_trans (o.rot (A,B) v) (toOld a) t (pull g) ht η).trans
      (congrArg (fun ξ => (φ (o.rot (A,B) v) (pull g) ξ : H)) e)
  · intro v w f g h hv ψ
    exact DFunLike.congr_fun (old.even v w (pull f) (pull g) (spacelike_pull h) hv) ψ
  · intro v w f g h hv hw ψ
    exact DFunLike.congr_fun (old.odd v w (pull f) (pull g) (spacelike_pull h) hv hw) ψ

end
end TargetReconstruction.Donor
