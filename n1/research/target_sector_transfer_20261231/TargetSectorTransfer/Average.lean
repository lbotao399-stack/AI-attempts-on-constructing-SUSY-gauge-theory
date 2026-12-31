import TargetReconstruction.WardInputs.Vanish

/-! Reverse transport of identities with finitely many smeared words. -/

namespace TargetReconstruction.SectorTransfer
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {δ δstar : Fin 2 → Module.End ℂ V} {Q Qstar : Fin 2 → Module.End ℂ T.domain}

open SectorIdentity
variable {S : Type} [MeasurableSpace S] {P : Measure S} {F : S → Theory V} {W : Wightman o T}

/-- Vacuum words separate vectors of the full Hilbert space. -/
theorem by_words (h : Wightman o T) {x y : T.H}
    (u : ∀ w, ⟪(T.word w (vac h):T.H), x⟫_ℂ = ⟪(T.word w (vac h):T.H), y⟫_ℂ) : x = y := by
  apply h.cyclic.eq_of_inner_right ℂ
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨w,rfl⟩ := hz
    exact u w
  | zero => simp
  | add _ _ _ _ ha hb => rw [inner_add_left, inner_add_left, ha, hb]
  | smul c _ _ ha => rw [inner_smul_left, inner_smul_left, ha]

theorem mean (dec : Decomposes o T W P F) (w : Word V) :
    Mean P (fun s => ⟪vac (dec.wightman s), (F s).word w (vac (dec.wightman s))⟫_ℂ)
      ⟪vac W, T.word w (vac W)⟫_ℂ := by
  obtain ⟨u,_,he,h⟩ := dec.part Set.univ MeasurableSet.univ
  have e : u = vac W := Subtype.ext (he rfl)
  obtain ⟨hi,hp⟩ := h w
  rw [MeasureTheory.setIntegral_univ, e] at hp
  exact ⟨hi,hp⟩

theorem mean_pair (dec : Decomposes o T W P F) (u w : Word V) :
    Mean P (fun s => ⟪(F s).word u (vac (dec.wightman s)),
      (F s).word w (vac (dec.wightman s))⟫_ℂ)
      ⟪T.word u (vac W), T.word w (vac W)⟫_ℂ := by
  have h := mean dec (dagger o u ++ w)
  simp only [append_word, ← adjoint_word W, ← adjoint_word (dec.wightman _)] at h
  exact h

/-- Average a polynomial matrix element, with no restriction on the two testing words. -/
theorem mean_combo (dec : Decomposes o T W P F) {n : ℕ} (c : Fin n → ℂ)
    (p : Fin n → Word V) (u w : Word V) :
    Mean P (fun s => ⟪(F s).word u (vac (dec.wightman s)),
      combo (F s) c p ((F s).word w (vac (dec.wightman s)))⟫_ℂ)
      ⟪T.word u (vac W), combo T c p (T.word w (vac W))⟫_ℂ := by
  have h := mean_sum fun i => mean_mul (c i) (mean_pair dec u (p i ++ w))
  simpa only [combo, inner_sum, inner_smul_right, append_word] using h

/-- An identity almost everywhere holds in the average on the entire common domain. -/
theorem reflect (dec : Decomposes o T W P F) {n : ℕ} (c : Fin n → ℂ)
    (p : Fin n → Word V) (h : ∀ᵐ s ∂P, ∀ x, combo (F s) c p x = 0) :
    ∀ x, combo T c p x = 0 := by
  have hz (u w : Word V) : ⟪T.word u (vac W), combo T c p (T.word w (vac W))⟫_ℂ = 0 := by
    rw [← (mean_combo dec c p u w).2]
    apply integral_eq_zero_of_ae
    filter_upwards [h] with s hs
    rw [hs, inner_zero_right]
    rfl
  have ha (u : Word V) :
      combo T (fun i => conj (c i)) (fun i => dagger o (p i)) (T.word u (vac W)) = 0 := by
    apply Subtype.ext
    apply by_words W
    intro w
    change ⟪T.word w (vac W), combo T _ _ _⟫_ℂ = ⟪T.word w (vac W), (0:T.domain)⟫_ℂ
    rw [← adjoint_combo W, inner_zero_right, ← inner_conj_symm, hz, map_zero]
  intro x
  apply Subtype.ext
  apply by_words W
  intro u
  change ⟪T.word u (vac W), combo T c p x⟫_ℂ = ⟪T.word u (vac W), (0:T.domain)⟫_ℂ
  rw [← inner_conj_symm, adjoint_combo W, ha, inner_zero_right, inner_zero_right, map_zero]

end
end TargetReconstruction.SectorTransfer
