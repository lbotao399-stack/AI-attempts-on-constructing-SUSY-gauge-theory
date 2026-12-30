import SchwartzKernel.Reproduce

/-! # Functionals on functions supported in a closed set

`Loc K ℓ`: `ℓ` is linear on the Schwartz functions with support in `K` and bounded there by a seminorm. Such a functional may be taken inside
the integral of a family with support in `K` (`Loc.integral`). -/

noncomputable section

open scoped ContDiff SchwartzMap Topology
open MeasureTheory Filter Metric

namespace SchwartzKernel

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Linear and bounded on the functions with support in `K`. -/
structure Loc (K : Set V) (ℓ : 𝓢(V, ℂ) → ℂ) : Prop where
  lin : ∀ (c : ℂ) (f f' : 𝓢(V, ℂ)), tsupport f ⊆ K → tsupport f' ⊆ K → ℓ (c • f + f') = c * ℓ f + ℓ f'
  bdd : ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ f : 𝓢(V, ℂ), tsupport f ⊆ K → ‖ℓ f‖ ≤ C * sn m f

theorem tsupport_zero_sub (K : Set V) : tsupport (0 : 𝓢(V, ℂ)) ⊆ K := by
  have : ((0 : 𝓢(V, ℂ)) : V → ℂ) = fun _ => 0 := rfl
  rw [this, tsupport]; simp

/-- The functions with support in `K`. -/
def suppIn (K : Set V) (hK : IsClosed K) : Submodule ℂ 𝓢(V, ℂ) where
  carrier := {f | tsupport f ⊆ K}
  zero_mem' := tsupport_zero_sub K
  add_mem' {f g} hf hg := by
    refine closure_minimal (fun x hx => ?_) hK
    by_contra h
    have hf0 : f x = 0 := image_eq_zero_of_nmem_tsupport fun q => h (hf q)
    have hg0 : g x = 0 := image_eq_zero_of_nmem_tsupport fun q => h (hg q)
    exact hx (show f x + g x = 0 by rw [hf0, hg0, add_zero])
  smul_mem' c f hf := by
    refine closure_minimal (fun x hx => hf (subset_tsupport _ fun h0 => hx ?_)) hK
    change c • f x = 0
    rw [h0, smul_zero]

variable {K : Set V} {ℓ : 𝓢(V, ℂ) → ℂ}

theorem Loc.zero (h : Loc K ℓ) : ℓ 0 = 0 := by
  have := h.lin 1 0 0 (tsupport_zero_sub K) (tsupport_zero_sub K)
  simpa using this

theorem Loc.mono (h : Loc K ℓ) {K' : Set V} (s : K' ⊆ K) : Loc K' ℓ :=
  ⟨fun c f f' hf hf' => h.lin c f f' (hf.trans s) (hf'.trans s), by
    obtain ⟨C, m, hC, hb⟩ := h.bdd; exact ⟨C, m, hC, fun f hf => hb f (hf.trans s)⟩⟩

/-- The functional as a linear map on the subspace. -/
def Loc.map (h : Loc K ℓ) (hK : IsClosed K) : suppIn K hK →ₗ[ℂ] ℂ where
  toFun f := ℓ f
  map_add' f g := by simpa using h.lin 1 f g f.2 g.2
  map_smul' c f := by simpa [h.zero] using h.lin c f 0 f.2 (tsupport_zero_sub K)

variable {A : Type*} [MeasurableSpace A] {μ : Measure A} [TopologicalSpace A] [OpensMeasurableSpace A] [SecondCountableTopology A]

/-- The functional commutes with integrals of families with support in `K`. -/
theorem Loc.integral (h : Loc K ℓ) (hK : IsClosed K) (G : A → 𝓢(V, ℂ)) (hG : Continuous G) (hs : ∀ a, tsupport (G a) ⊆ K)
    (f : 𝓢(V, ℂ)) (hfK : tsupport f ⊆ K) (hf : ∀ x, f x = ∫ a, G a x ∂μ) (hi : ∀ m, Integrable (fun a => sn m (G a)) μ) :
    ∫ a, ℓ (G a) ∂μ = ℓ f := by
  obtain ⟨C, m, hC, hL⟩ := h.bdd
  let L := h.map hK
  let G' : A → suppIn K hK := fun a => ⟨G a, hs a⟩
  have sub (u v : suppIn K hK) : ‖L u - L v‖ ≤ C * sn m ((u : 𝓢(V, ℂ)) - (v : 𝓢(V, ℂ))) := by
    rw [← map_sub]; exact hL _ (u - v).2
  have cont : Continuous fun a => ℓ (G a) := by
    rw [continuous_iff_continuousAt]
    intro a
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun b => sub (G' b) (G' a)) ?_)
    have : Continuous fun b => C * sn m (G b - G a) := continuous_const.mul ((continuous_sn m).comp (hG.sub continuous_const))
    simpa using this.tendsto a
  have int : Integrable (fun a => ℓ (G a)) μ :=
    ((hi m).const_mul C).mono' cont.aestronglyMeasurable (Eventually.of_forall fun a => hL _ (hs a))
  let R : suppIn K hK →ₗ[ℂ] Jets V m × ℂ := ((J m : 𝓢(V, ℂ) →L[ℂ] Jets V m).toLinearMap.comp (suppIn K hK).subtype).prod L
  let S : Submodule ℂ (Jets V m × ℂ) := (LinearMap.range R).topologicalClosure
  have hS : ∀ z ∈ S, ‖z.2‖ ≤ C * ‖z.1‖ := by
    intro z hz
    have cl : IsClosed {z : Jets V m × ℂ | ‖z.2‖ ≤ C * ‖z.1‖} :=
      isClosed_le continuous_snd.norm (continuous_const.mul continuous_fst.norm)
    refine closure_minimal ?_ cl hz
    rintro _ ⟨u, rfl⟩
    exact (hL u u.2).trans (mul_le_mul_of_nonneg_left (sn_le_norm_jet m _) hC)
  have mem (u : suppIn K hK) : R u ∈ S := Submodule.le_topologicalClosure _ ⟨u, rfl⟩
  have i1 := integrable_clm (μ := μ) G hG hi (J m)
  have z := S.sub_mem (integral_mem_closed S (Submodule.isClosed_topologicalClosure _) (fun a => R (G' a))
    (i1.prodMk int) fun a => mem _) (mem ⟨f, hfK⟩)
  have e : ∫ a, R (G' a) ∂μ = (J m f, ∫ a, ℓ (G a) ∂μ) := by
    rw [← integral_jet G hG f hf hi m]; exact integral_pair i1 int
  have b := hS _ z
  rw [e] at b
  have h1 : ((J m f, ∫ a, ℓ (G a) ∂μ) - R ⟨f, hfK⟩).1 = 0 := sub_self (J m f)
  have h2 : ((J m f, ∫ a, ℓ (G a) ∂μ) - R ⟨f, hfK⟩).2 = ∫ a, ℓ (G a) ∂μ - ℓ f := rfl
  rw [h1, h2, norm_zero, mul_zero] at b
  exact sub_eq_zero.mp (norm_le_zero_iff.mp b)

end SchwartzKernel
