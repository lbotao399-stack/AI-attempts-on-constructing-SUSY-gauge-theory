import TargetReconstruction.FluxInputs.Nodes
import TargetReconstruction.WardInputs.Orthogonal
import TargetReconstruction.ScalingClause.Vectors

namespace TargetReconstruction.Flux.Lattice
open Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 400000

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {Ω : T.domain} {J : V} {D : V →ₗ[ℂ] V}

open Scaling

/-- Translation invariance makes the vacuum expectation proportional to the integral. -/
theorem exists_onePoint (hW : Wightman o T) (hΩ : (Ω : T.H) = T.vacuum) (l : V) :
    ∃ c : ℂ, ∀ f, ⟪(Ω : T.H), T.field l f Ω⟫_ℂ = c * ∫ x, f x := by
  obtain ⟨h, -, h1⟩ := exists_unit
  have hl (z : ℂ) (f g : Test) : ⟪(Ω : T.H), T.field l (z • f + g) Ω⟫_ℂ = z * ⟪(Ω : T.H), T.field l f Ω⟫_ℂ + ⟪(Ω : T.H), T.field l g Ω⟫_ℂ := by
    rw [hW.linear, Submodule.coe_add, Submodule.coe_smul, inner_add_right, inner_smul_right]
  have h0 : ⟪(Ω : T.H), T.field l 0 Ω⟫_ℂ = 0 := by have := hl 1 0 0; simpa using this
  let w : Test →L[ℂ] ℂ := ⟨{ toFun := fun f => ⟪(Ω : T.H), T.field l f Ω⟫_ℂ, map_add' := fun f g => by have := hl 1 f g; rwa [one_smul, one_mul] at this
                             map_smul' := fun z f => by have := hl z f 0; rwa [add_zero, h0, add_zero] at this }, hW.tempered l Ω Ω⟩
  have hw (a : Space) (f : Test) : w (tr a f) = w f := by
    have e0 : T.poincare a 1 (Ω : T.H) = Ω := by rw [hΩ, hW.vacuum_invariant]
    have h2 := (T.poincare a 1).inner_map_map (Ω : T.H) (T.field l f Ω)
    rw [e0, Ward.Orthogonal.translate_field hW a l f e0] at h2
    exact h2
  refine ⟨w h, fun f => ?_⟩
  have := swap_tr w h f
  simp only [hw, integral_mul_const, h1, one_mul] at this
  rw [mul_comm]; exact this

/-- The continuation of a one-point function is constant. -/
theorem continued_one (hW : Wightman o T) (hΩ : (Ω : T.H) = T.vacuum) (l : V) {c : ℂ}
    (hc : ∀ f, ⟪(Ω : T.H), T.field l f Ω⟫_ℂ = c * ∫ x, f x) (z : Fin 1 → Fin 4 → ℂ) : T.continued (fun _ : Fin 1 => l) z = c := by
  have hz : z ∈ tube 1 := fun i j ij => absurd ij (by omega)
  refine sub_eq_zero.mp (Wick.tube_zero ((hW.analytic (fun _ : Fin 1 => l)).sub (differentiableOn_const c)) (fun h _ => ?_) z hz)
  obtain ⟨b1, b2⟩ := hW.boundary (fun _ : Fin 1 => l) h
  have hv : (⟨T.vacuum, hW.vacuum_mem⟩ : T.domain) = Ω := Subtype.ext hΩ.symm
  have e : ⟪T.vacuum, (T.word (List.ofFn fun j => ((fun _ : Fin 1 => l) j, h j)) ⟨T.vacuum, hW.vacuum_mem⟩ : T.H)⟫_ℂ = c * ∫ x, h 0 x := by
    rw [hv, ← hΩ, ← hc]; simp [Theory.word]
  rw [e] at b2
  have lim := b2.sub_const (c * ∫ x, h 0 x)
  rw [sub_self] at lim
  refine lim.congr' (eventually_mem_nhdsWithin.mono fun ε hε => ?_)
  have i2 : Integrable fun x : Fin 1 → Space => h 0 (x 0) :=
    ((volume_preserving_funUnique (Fin 1) Space).integrable_comp_emb (MeasurableEquiv.funUnique (Fin 1) Space).measurableEmbedding).mpr
      ((h 0).integrable (μ := volume))
  simp only [Fin.prod_univ_one] at b1 ⊢
  change _ = ∫ x : Fin 1 → Space, h 0 (x 0) * (T.continued (fun _ : Fin 1 => l) (shifted ε x) - c)
  simp only [mul_sub]
  rw [integral_sub (b1 ε hε) (i2.mul_const c), integral_mul_const, Scaling.integral_one, mul_comm c]

/-- The normalized one-point function equals its value at the origin. -/
theorem one_point (W : Wightman o T) (hΩ : (Ω : T.H) = T.vacuum) (v : V)
    (f : Test) (hf : ∫ x, f x = 1) :
    ⟪(Ω : T.H), T.field v f Ω⟫_ℂ = number T v := by
  obtain ⟨c, hc⟩ := exists_onePoint W hΩ v
  rw [hc, hf, mul_one, number, continued_one W hΩ v hc]

end
end TargetReconstruction.Flux.Lattice

