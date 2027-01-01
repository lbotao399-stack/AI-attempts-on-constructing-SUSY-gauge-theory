import GapAverage.Square.Nodes
import GapAverage.Frames.Basic

/-!
# The ring relation in two frames of the same theory
-/

noncomputable section
open GoT
open Paper (Field)
open TargetReconstruction (Ops Wightman Regular)
open GapFromTarget (Names Frame)
open scoped InnerProductSpace

namespace GapAverage.Square

open GapAverage.Frames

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
private def transport (fr : Frame o j d δ δstar N F K) (fr' : Frame o j d δ δstar N F K')
    (l : K.L ≃ₗ[ℂ] K'.L) (hl : ∀ v, l (fr.q v) = fr'.q v)
    (hF : Wightman o F) (hr : Regular F) (S : K.ShortDistance 6 6) : K'.ShortDistance 6 6 := by
  let u := (e fr hF hr).symm ≪≫ₗ e fr' hF hr
  have hu (ψ : F.domain) : u (e fr hF hr ψ) = e fr' hF hr ψ := by
    simp only [u, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  have hi (v w) : ⟪(u v : K'.H), (u w : K'.H)⟫_ℂ = ⟪(v : K.H), (w : K.H)⟫_ℂ := by
    obtain ⟨ψ, rfl⟩ := (e fr hF hr).surjective v
    obtain ⟨χ, rfl⟩ := (e fr hF hr).surjective w
    rw [hu, hu, inner_e, inner_e]
  have he (k v) : ‖(K'.U.energy k (u v) : K'.H)‖ = ‖(K.U.energy k v : K.H)‖ := by
    obtain ⟨ψ, rfl⟩ := (e fr hF hr).surjective v
    rw [hu, energy_e, energy_e, fr.i.norm_map, fr'.i.norm_map]
  have hf (A h v) : K'.field A h (u v) = u (K.field (l.symm A) h v) := by
    obtain ⟨a, rfl⟩ := fr'.surjective A
    obtain ⟨ψ, rfl⟩ := (e fr hF hr).surjective v
    rw [hu, field_e, ← hl, LinearEquiv.symm_apply_apply, field_e, hu]
  have hl' : ∀ v, l.symm (fr'.q v) = fr.q v := fun v => l.symm_apply_eq.mpr (hl v).symm
  have mem {k : ℕ} {A : K'.L} (h : A ∈ K'.dim k) : l.symm A ∈ K.dim k := label_mem fr' fr l.symm hl' h
  refine {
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
  }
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

private theorem label_nonscalar (l : K.L ≃ₗ[ℂ] K'.L)
    (rot : ∀ g A, l (K.rot g A) = K'.rot g (l A)) :
    K.nonscalar ≤ K'.nonscalar.comap l.toLinearMap := by
  apply Submodule.span_le.mpr
  rintro _ ⟨g, W, rfl⟩
  change l (K.rot g W - W) ∈ K'.nonscalar
  rw [map_sub, rot]
  exact Submodule.subset_span ⟨g, l W, rfl⟩

/-- The ring relation holds in the second frame with the same constant. -/
theorem ringNode : RingNode := by
  rintro V _ _ o j d δ δstar N F K K' hF hr ⟨fr⟩ ⟨fr'⟩ S ξ ⟨Y, E, t, k, ht, hY, hD, hrot, hc, hbound⟩
  obtain ⟨l, hl⟩ := labelEquiv fr fr'
  let S' := transport fr fr' l hl hF hr S
  have rot := label_rot fr fr' l hl
  have varb (A) : l (K.δb 0 A) = K'.δb 0 (l A) := by
    obtain ⟨v, rfl⟩ := fr.surjective A
    rw [fr.variation_star, map_neg, hl, hl, fr'.variation_star]
  have hφ : l.symm K'.φ = K.φ := by
    rw [fr'.φ, ← hl, LinearEquiv.symm_apply_apply, fr.φ]
  have c (x y) : S'.c x y K'.φ K'.φ = S.c x y K.φ K.φ := by
    change S.c x y (l.symm K'.φ) (l.symm K'.φ) = _
    rw [hφ]
  have D (x y) : S'.D x y K'.φ K'.φ = l (S.D x y K.φ K.φ) := by
    change l (S.D x y (l.symm K'.φ) (l.symm K'.φ)) = _
    rw [hφ]
  refine ⟨S', l ∘ Y, l ∘ E, t, k, ht, ?_, ?_, ?_, ?_, fun ℓ => hbound (ℓ.comp l.toLinearMap)⟩
  · intro s
    obtain ⟨hm, hA, hz⟩ := hY s
    refine ⟨label_mem fr fr' l hl hm, fun A => ?_, fun z M hM => ?_⟩
    · rw [Function.comp_apply, ← rot, hA]
    · rw [Function.comp_apply, ← rot, hz z M hM, map_smul]
  · intro s hs
    rw [D, Function.comp_apply, Function.comp_apply, ← varb, ← map_sub, ← map_sub]
    exact label_nonscalar l rot (hD s hs)
  · intro s hs g
    rw [Function.comp_apply, Function.comp_apply, ← varb, ← map_add, ← rot, hrot s hs g]
  · simpa only [c] using hc

end GapAverage.Square
