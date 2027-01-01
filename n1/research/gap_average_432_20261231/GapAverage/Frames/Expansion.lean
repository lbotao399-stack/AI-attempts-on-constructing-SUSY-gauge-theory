import GapAverage.Frames.Basic

/-!
# Short distance expansions in two frames of the same theory
-/

noncomputable section
open GoT
open Paper (Field)
open TargetReconstruction (Ops Wightman Regular)
open GapFromTarget (Names Frame)
open scoped InnerProductSpace

namespace GapAverage.Frames

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {j : (Field → ℂ) →ₗ[ℂ] V}
  {d : Fin 4 → V →ₗ[ℂ] V} {δ δstar : Fin 2 → V →ₗ[ℂ] V} {N : Names V}
  {F : TargetReconstruction.Theory V} {K K' : GoT.Theory}

/-- Both label spaces are the quotient by the fields that vanish in F. -/
private theorem labelEquiv (fr : Frame o j d δ δstar N F K) (fr' : Frame o j d δ δstar N F K') :
    ∃ l : K.L ≃ₗ[ℂ] K'.L, ∀ v, l (fr.q v) = fr'.q v := by
  have hk : LinearMap.ker fr.q = LinearMap.ker fr'.q := by
    ext v
    rw [LinearMap.mem_ker, LinearMap.mem_ker, fr.kernel, fr'.kernel]
  refine ⟨(fr.q.quotKerEquivOfSurjective fr.surjective).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ hk ≪≫ₗ fr'.q.quotKerEquivOfSurjective fr'.surjective, fun v => ?_⟩
  simp only [LinearEquiv.trans_apply, LinearMap.quotKerEquivOfSurjective_symm_apply,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]

private theorem label_mem (fr : Frame o j d δ δstar N F K) (fr' : Frame o j d δ δstar N F K')
    (l : K.L ≃ₗ[ℂ] K'.L) (hl : ∀ v, l (fr.q v) = fr'.q v) {n : ℕ} {A : K.L} (hA : A ∈ K.dim n) :
    l A ∈ K'.dim n := by
  rw [fr.dim] at hA
  obtain ⟨v, hv, rfl⟩ := hA
  rw [hl, fr'.dim]
  exact ⟨v, hv, rfl⟩

private theorem label_rot (fr : Frame o j d δ δstar N F K) (fr' : Frame o j d δ δstar N F K')
    (l : K.L ≃ₗ[ℂ] K'.L) (hl : ∀ v, l (fr.q v) = fr'.q v) (g : SL2 × SL2) (A : K.L) :
    l (K.rot g A) = K'.rot g (l A) := by
  obtain ⟨v, rfl⟩ := fr.surjective A
  rw [fr.rot, hl, hl, fr'.rot]

/-- Change the labels in the coefficients and the smooth vectors in the remainder estimate. -/
private theorem transport (fr : Frame o j d δ δstar N F K) (fr' : Frame o j d δ δstar N F K')
    (l : K.L ≃ₗ[ℂ] K'.L) (hl : ∀ v, l (fr.q v) = fr'.q v)
    (u : K.U.smooth ≃ₗ[ℂ] K'.U.smooth)
    (hi : ∀ v w, ⟪(u v : K'.H), (u w : K'.H)⟫_ℂ = ⟪(v : K.H), (w : K.H)⟫_ℂ)
    (he : ∀ k v, ‖(K'.U.energy k (u v) : K'.H)‖ = ‖(K.U.energy k v : K.H)‖)
    (hf : ∀ A h v, K'.field A h (u v) = u (K.field (l.symm A) h v))
    {n m : ℕ} (S : K.ShortDistance n m) : Nonempty (K'.ShortDistance n m) := by
  have hl' : ∀ v, l.symm (fr'.q v) = fr.q v := fun v => l.symm_apply_eq.mpr (hl v).symm
  have mem {k : ℕ} {A : K'.L} (h : A ∈ K'.dim k) : l.symm A ∈ K.dim k := label_mem fr' fr l.symm hl' h
  refine ⟨{
    order := S.order
    weight := S.weight
    δ := S.δ
    δ_pos := S.δ_pos
    c := fun x y => (S.c x y).compl₁₂ l.symm.toLinearMap l.symm.toLinearMap
    D := fun x y => ((S.D x y).compl₁₂ l.symm.toLinearMap l.symm.toLinearMap).compr₂ l.toLinearMap
    D_mem := fun x y A hA B hB => label_mem fr fr' l hl (S.D_mem x y _ (mem hA) _ (mem hB))
    r₀ := S.r₀
    r₀_pos := S.r₀_pos
    remainder := ?_
    growth := fun κ A hA B hB ℓ => S.growth κ _ (mem hA) _ (mem hB) (ℓ.comp l.toLinearMap)
    continuous := fun κ A hA B hB ℓ => S.continuous κ _ (mem hA) _ (mem hB) (ℓ.comp l.toLinearMap)
    covariant := ?_
  }⟩
  · intro κ A hA B hB
    obtain ⟨C, hC⟩ := S.remainder κ _ (mem hA) _ (mem hB)
    refine ⟨C, fun x y hxy hx hy f g t hfx hgy ht v' w' s hs => ?_⟩
    obtain ⟨v, rfl⟩ := u.surjective v'
    obtain ⟨w, rfl⟩ := u.surjective w'
    filter_upwards [hC x y hxy hx hy f g t hfx hgy ht v w s hs] with i h
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe,
      hf, LinearEquiv.symm_apply_apply, ← map_smul u, ← map_sub u, hi, he]
    exact h
  · intro A B hA hB x y x' y' hx hy X hX Y hY
    obtain ⟨hc, hD⟩ := S.covariant A B hA hB x y x' y' hx hy _ (mem hX) _ (mem hY)
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe,
      label_rot fr' fr l.symm hl', hc, hD, label_rot fr fr' l hl, and_self]

/-- Two frames of the same theory have the same short distance expansions. -/
theorem expansionNode : ExpansionNode := by
  rintro V _ _ o j d δ δstar N F K K' hF hr ⟨fr⟩ ⟨fr'⟩ n m ⟨S⟩
  obtain ⟨l, hl⟩ := labelEquiv fr fr'
  let u := (e fr hF hr).symm ≪≫ₗ e fr' hF hr
  have hu (ψ : F.domain) : u (e fr hF hr ψ) = e fr' hF hr ψ := by
    simp only [u, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  refine transport fr fr' l hl u ?_ ?_ ?_ S
  · intro v w
    obtain ⟨ψ, rfl⟩ := (e fr hF hr).surjective v
    obtain ⟨χ, rfl⟩ := (e fr hF hr).surjective w
    rw [hu, hu, inner_e, inner_e]
  · intro k v
    obtain ⟨ψ, rfl⟩ := (e fr hF hr).surjective v
    rw [hu, energy_e, energy_e, fr.i.norm_map, fr'.i.norm_map]
  · intro A h v
    obtain ⟨a, rfl⟩ := fr'.surjective A
    obtain ⟨ψ, rfl⟩ := (e fr hF hr).surjective v
    rw [hu, field_e, ← hl, LinearEquiv.symm_apply_apply, field_e, hu]

end GapAverage.Frames
