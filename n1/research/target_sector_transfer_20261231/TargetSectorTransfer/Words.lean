import TargetSectorTransfer.Fixed
import TargetSectorTransfer.Pull
import TargetReconstruction.WardInputs.Vanish
import TargetReconstruction.WardInputs.Compose

/-! Use the invariant bra of an arbitrary event to transfer the Ward identity. -/

namespace TargetReconstruction.SectorTransfer
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {δ δstar : Fin 2 → Module.End ℂ V} {Q Qstar : Fin 2 → Module.End ℂ T.domain}

/-- The second invariant vector can be the one supplied by the decomposition for any event. -/
theorem orthogonal (W : Wightman o T) (D : ChargeLaws o T δ δstar Q Qstar)
    (α : Fin 2) (w : Word V) (Ω : T.domain) (hΩ : (Ω:T.H) = T.vacuum)
    (u : T.domain) (hu : ∀ a, T.poincare a 1 u = u) :
    ⟪(u:T.H),T.vary o (δ α) w Ω⟫_ℂ = 0 := by
  have h := fixed D α Ω fun a => by rw [hΩ, W.vacuum_invariant]
  rw [← acts D α Ω h.1, ← D.adjoint α u, (fixed D α u hu).2, Submodule.coe_zero,
    inner_zero_left]

theorem word_charges (W : Wightman o T) (R : Regular T)
    (hb : ∃ b : ℕ → V, Submodule.span ℂ (Set.range b) = ⊤)
    {S : Type} [MeasurableSpace S] {P : Measure S} {F : S → Theory V}
    (dec : Decomposes o T W P F) (D : ChargeLaws o T δ δstar Q Qstar) :
    ∀ᵐ s ∂P, ∃ A B : Fin 2 → (F s).domain →ₗ[ℂ] (F s).H,
      WordCharges o (F s) δ (fun α => o.adjointVariation (δ α)) A B := by
  have hv (α : Fin 2) : ∀ᵐ s ∂P, Ward.Vanishes o (F s) (δ α) := by
    refine Ward.vanishNode V o T W hb S P F dec (δ α) ?_
    intro w Ω hΩ u hu
    have m : u ∈ T.domain := (R.smooth u).mpr (by simp only [hu]; exact contDiff_const)
    exact orthogonal W D α w Ω hΩ ⟨u,m⟩ hu
  filter_upwards [ae_all_iff.mpr hv, Ward.rotates_sector dec hb (rotates W D)] with s h k
  obtain ⟨A,B,u,_⟩ := Ward.operatorNode Ward.adjointNode V o (F s) (dec.wightman s) δ h k
  exact ⟨A,B,u⟩

/-- Replace the canonical adjoint variation by any representative of the same field. -/
theorem replace_star {A B : Fin 2 → T.domain →ₗ[ℂ] T.H}
    (C : WordCharges o T δ (fun α => o.adjointVariation (δ α)) A B)
    (hs : ∀ α v f, T.field (δstar α v) f = T.field (o.adjointVariation (δ α) v) f) :
    WordCharges o T δ δstar A B where
  adjoint := C.adjoint
  variation := C.variation
  variation_star := by
    intro α v f g hg x hx y hy
    rw [hs]
    exact C.variation_star α v f g hg x hx y hy
  covariant := C.covariant

end
end TargetReconstruction.SectorTransfer
