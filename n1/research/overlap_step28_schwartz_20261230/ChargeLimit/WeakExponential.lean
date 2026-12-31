import ChargeLimit.SegmentDerivative

/-! Pairing a local family of cut exponentials with an arbitrary
tempered distribution is holomorphic. We only require continuity
of the original family in Schwartz topology. -/
noncomputable section
open Filter MeasureTheory Set Complex
open scoped Topology SchwartzMap
namespace ChargeLimit.Tubes

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : E →L[ℂ] (V →L[ℝ] ℂ))

def variation (f : 𝓢(V,ℂ)) : E →ₗ[ℂ] 𝓢(V,ℂ) where
  toFun h := SchwartzMap.smulLeftCLM ℂ (L h) f
  map_add' := by
    intro h v
    ext x
    simp only [SchwartzMap.smulLeftCLM_apply_apply (L _).hasTemperateGrowth,add_apply]
    rw [map_add,add_apply,add_smul]
  map_smul' := by
    intro z h
    ext x
    simp only [SchwartzMap.smulLeftCLM_apply_apply (L _).hasTemperateGrowth,
      smul_apply,RingHom.id_apply]
    rw [map_smul,smul_apply,smul_smul]
    rfl

lemma variation_apply (f : 𝓢(V,ℂ)) (h : E) (ξ : V) :
    variation L f h ξ = L h ξ * f ξ :=
  SchwartzMap.smulLeftCLM_apply_apply (L h).hasTemperateGrowth _ _

variable {U : Set E} {G : E → 𝓢(V,ℂ)} {g : V → ℂ}

lemma variation_path (ho : IsOpen U)
    (he : ∀ z ∈ U, ∀ ξ, G z ξ = g ξ * exp (L z ξ))
    (x h : E) (t : ℝ) (ht : x + t • h ∈ U) (ξ : V) :
    HasDerivAt (fun s : ℝ => G (x + s • h) ξ)
      (variation L (G (x + t • h)) h ξ) t := by
  let K := (ContinuousLinearMap.apply ℝ ℂ ξ).comp ((L.restrictScalars ℝ))
  have hu : HasDerivAt (fun s : ℝ => x + s • h) h t := by
    simpa using (((hasDerivAt_id' t).smul_const h).const_add x)
  have hv : HasDerivAt (fun s : ℝ => L (x + s • h) ξ) (L h ξ) t :=
    K.hasFDerivAt.comp_hasDerivAt t hu
  have hd := hv.cexp.const_mul (g ξ)
  rw [variation_apply,he _ ht]
  have hh : (fun s : ℝ => G (x+s • h) ξ) =ᶠ[𝓝 t] (fun s => g ξ * exp (L (x+s • h) ξ)) :=
    (hu.continuousAt.eventually (ho.eventually_mem ht)).mono fun s hs => he _ hs ξ
  rw [show L h ξ * (g ξ * exp (L (x + t • h) ξ)) =
    g ξ * (exp (L (x+t • h) ξ) * L h ξ) from by ring]
  exact hd.congr_of_eventuallyEq hh

variable [FiniteDimensional ℂ E]

theorem holomorphic_pairing (ho : IsOpen U) (hc : ContinuousOn G U)
    (he : ∀ z ∈ U, ∀ ξ, G z ξ = g ξ * exp (L z ξ)) (F : 𝓢(V,ℂ) →L[ℂ] ℂ) :
    DifferentiableOn ℂ (fun z => F (G z)) U := by
  let D (z : E) : E →L[ℂ] ℂ :=
    (F.toLinearMap.comp (variation L (G z))).toContinuousLinearMap
  have hv (h : E) : ContinuousOn (fun z => variation L (G z) h) U :=
    (SchwartzMap.smulLeftCLM ℂ (⇑(L h))).continuous.comp_continuousOn hc
  have hD : ContinuousOn D U :=
    continuousOn_clm_apply.mpr fun h => F.continuous.comp_continuousOn (hv h)
  intro x hx
  apply DifferentiableAt.differentiableWithinAt
  refine (segment_derivative (f:=fun z => F (G z)) (ho.mem_nhds hx)
    (hD.continuousAt (ho.mem_nhds hx)) ?_ hD).differentiableAt
  intro h hh
  have hp : ContinuousOn (fun t : ℝ => variation L (G (x + t • h)) h) (Icc 0 1) :=
    (hv h).comp (by fun_prop) (show MapsTo (fun t : ℝ => x + t • h) (Icc 0 1) U
      from fun t ht => hh t ht)
  have hi := unit_difference (fun t : ℝ => G (x + t • h)) _ hp
    (fun t ht => variation_path L ho he x h t (hh t ht)) F
  simp only [one_smul,zero_smul,add_zero] at hi
  exact hi

end ChargeLimit.Tubes
