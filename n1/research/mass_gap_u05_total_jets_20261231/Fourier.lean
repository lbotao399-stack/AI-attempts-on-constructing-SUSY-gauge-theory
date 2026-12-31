import TotalJets.Localization

/-! # No polynomial torsion in a nonzero cyclic submodule -/

noncomputable section
namespace TotalJets
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000

open Filter Topology Function LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.Symmetry
open scoped ContDiff
variable {n : ℕ} {P Q : Raw} {μ ν : Fin 4}
open LatticeGap.Smooth
variable {Φ : Smooth} {x y : R4} {a : Fin 3}
variable {w : R4 → Fin 3 → ℂ}

/-! The Fourier readings of total derivatives have a scalar symbol. -/

variable {V W W' : Label}

open GoT
open scoped SchwartzMap InnerProductSpace GoT.FourierTransform GoT.LineDeriv

variable (Φ : Smooth) (L : Module.Dual ℂ (Grassmann Φ.size))


def basisAxis (μ : Fin 4) : E4 := EuclideanSpace.single μ (1:ℝ)

theorem chart_axis (μ : Fin 4) : chart (basisAxis μ) = direction μ := by
  funext j
  exact (EuclideanSpace.single_apply μ (1:ℝ) j).trans (Pi.single_apply μ (1:ℝ) j).symm

theorem observe_deriv (μ : Fin 4) (V : Label) :
    observe Φ L (derivLabel μ V) = ∂_{basisAxis μ} (observe Φ L V) := by
  ext y
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, observe_apply]
  have e : ⇑(observe Φ L V) = view Φ L V ∘ chart := rfl
  rw [e, fderiv_comp y ((view_smooth Φ L V).differentiable (by simp) _) chart.differentiableAt,
    chart.hasFDerivAt.fderiv, ContinuousLinearMap.comp_apply]
  change _ = fderiv ℝ (view Φ L V) (chart y) (chart (basisAxis μ))
  rw [chart_axis]
  exact germ_scalar (cutoff Φ) L V μ _

def mode (z : E4) : Module.Dual ℂ Label where
  toFun V := 𝓕 (observe Φ L V) z
  map_add' V W := by rw [map_add, FourierTransform.fourier_add]; rfl
  map_smul' c V := by rw [map_smul, FourierTransform.fourier_smul]; rfl

def wave (r : ℝ) : ℂ := 2 * Real.pi * Complex.I * r

theorem mode_deriv (μ : Fin 4) (V : Label) (z : E4) :
    mode Φ L z (derivLabel μ V) = wave (z μ) * mode Φ L z V := by
  have h : (fun y : E4 => ⟪y,basisAxis μ⟫_ℝ).HasTemperateGrowth := by fun_prop
  change 𝓕 (observe Φ L (derivLabel μ V)) z = wave (z μ) * 𝓕 (observe Φ L V) z
  rw [observe_deriv, SchwartzMap.fourier_lineDerivOp_eq, GoT.smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply h]
  simp [wave,basisAxis, EuclideanSpace.inner_single_right, Complex.real_smul, mul_assoc]

/-! A symbol vanishing near one real frequency is the zero polynomial. -/

variable {V W W' : Label}

open GoT
open scoped SchwartzMap InnerProductSpace GoT.FourierTransform GoT.LineDeriv

open MvPolynomial

abbrev Poly := MvPolynomial (Fin 4) ℂ

theorem wave_injective : Injective wave := by
  intro r s h
  have e : (2:ℂ) * Real.pi * Complex.I ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  exact Complex.ofReal_injective (mul_left_cancel₀ e h)

theorem wave_grid (z : ℝ) {δ : ℝ} (d : 0 < δ) (k : ℕ) :
    ∃ S : Finset ℂ, (↑S : Set ℂ) ⊆ wave '' Metric.ball z δ ∧ k < S.card := by
  have a : (Metric.ball z δ).Infinite := by
    rw [Real.ball_eq_Ioo]
    exact Set.Ioo_infinite (by linarith)
  obtain ⟨S,e,g⟩ := (a.image wave_injective.injOn).exists_subset_card_eq (k+1)
  exact ⟨S,e,g.symm ▸ Nat.lt_succ_self k⟩

theorem symbol_zero (p : Poly) (z : E4)
    (h : ∀ᶠ y in 𝓝 z, eval (fun j => wave (y j)) p = 0) : p = 0 := by
  have t : Tendsto chart.symm (𝓝 (chart z)) (𝓝 z) := by
    simpa using chart.symm.continuous.continuousAt (x := chart z)
  obtain ⟨δ,d,g⟩ := Metric.eventually_nhds_iff.mp (t.eventually h)
  choose S hs he using fun j => wave_grid (chart z j) d (degreeOf j p)
  apply eq_zero_of_eval_zero_at_prod_finset p S he
  intro u hu
  choose v hv w using fun j => hs j (hu j)
  have a : dist v (chart z) < δ := (dist_pi_lt_iff d).mpr hv
  rw [show u = fun j => wave (v j) from (funext w).symm]
  exact g a

/-! Polynomial symbols act on the label quotient. -/

variable {V W W' : Label}

open GoT
open scoped SchwartzMap InnerProductSpace GoT.FourierTransform GoT.LineDeriv

open MvPolynomial

theorem algebra_of_derivs :
    ∃ A : Poly →ₐ[ℂ] Module.End ℂ Label, ∀ μ, A (X μ) = derivLabel μ := by
  have h : ∀ a ∈ Set.range derivLabel, ∀ b ∈ Set.range derivLabel, a * b = b * a := by
    rintro _ ⟨μ,rfl⟩ _ ⟨ν,rfl⟩
    exact LinearMap.ext (deriv_comm μ ν)
  letI := Algebra.adjoinCommRingOfComm ℂ h
  let T := Algebra.adjoin ℂ (Set.range derivLabel)
  let i : Fin 4 → T := fun μ => ⟨derivLabel μ, Algebra.subset_adjoin (Set.mem_range_self μ)⟩
  refine ⟨T.val.comp (aeval i), fun μ => ?_⟩
  rw [AlgHom.comp_apply, aeval_X]
  rfl

def applyPoly : Poly →ₐ[ℂ] Module.End ℂ Label := algebra_of_derivs.choose

theorem applyPoly_X (μ : Fin 4) : applyPoly (X μ) = derivLabel μ :=
  algebra_of_derivs.choose_spec μ

theorem applyPoly_C (c : ℂ) (V : Label) : applyPoly (C c) V = c • V := by
  change applyPoly (algebraMap ℂ Poly c) V = _
  rw [AlgHom.commutes]
  rfl

theorem mode_poly (Φ : Smooth) (L : Module.Dual ℂ (Grassmann Φ.size)) (z : E4) (p : Poly)
    (V : Label) :
    mode Φ L z (applyPoly p V) = eval (fun j => wave (z j)) p * mode Φ L z V := by
  induction p using MvPolynomial.induction_on generalizing V with
  | C c => rw [applyPoly_C, map_smul, smul_eq_mul, eval_C]
  | add p q ih ig => rw [map_add, LinearMap.add_apply, map_add, ih, ig, map_add, add_mul]
  | mul_X p j ih =>
    rw [map_mul, applyPoly_X, Module.End.mul_apply, ih, mode_deriv, eval_mul, eval_X, mul_assoc]

/-! No nonzero constant-coefficient equation holds on the orbit of a nonzero classical label. -/

variable {V W W' : Label}

open GoT
open scoped SchwartzMap InnerProductSpace GoT.FourierTransform GoT.LineDeriv

open MvPolynomial
variable {p : Poly}


theorem mode_continuous (Φ : Smooth) (L : Module.Dual ℂ (Grassmann Φ.size)) (V : Label) :
    Continuous (fun z => mode Φ L z V) := (𝓕 (observe Φ L V)).continuous

theorem mode_vanish (h : applyPoly p V = 0) (hp : p ≠ 0)
    (Φ : Smooth) (L : Module.Dual ℂ (Grassmann Φ.size)) (z : E4) :
    mode Φ L z V = 0 := by
  by_contra a
  apply hp
  refine symbol_zero p z ?_
  have g : ∀ᶠ y in 𝓝 z, mode Φ L y V ≠ 0 :=
    (mode_continuous Φ L V).continuousAt.eventually_ne a
  filter_upwards [g] with y hy
  have e := mode_poly Φ L y p V
  rw [h, map_zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_right hy

theorem torsion_free (h : applyPoly p V = 0) (hp : p ≠ 0) : V = 0 := by
  apply separating
  intro Φ L
  apply (FourierTransform.fourierCLE ℂ Test).injective
  rw [map_zero]
  ext z
  exact mode_vanish h hp Φ L z

theorem poly_injective (hp : p ≠ 0) : Injective (applyPoly p) := by
  intro V W h
  exact sub_eq_zero.mp (torsion_free (by rw [map_sub, h, sub_self]) hp)

theorem cyclic_injective (hV : V ≠ 0) :
    Injective fun p : Poly => applyPoly p V := by
  intro p q h
  change applyPoly p V = applyPoly q V at h
  by_contra d
  exact hV (torsion_free (by rw [map_sub, LinearMap.sub_apply, h, sub_self]) (sub_ne_zero.mpr d))

theorem deriv_injective (μ : Fin 4) : Injective (derivLabel μ) :=
  applyPoly_X μ ▸ poly_injective (p := X μ) (X_ne_zero _)

#print axioms TotalJets.basisAxis
#print axioms TotalJets.chart_axis
#print axioms TotalJets.observe_deriv
#print axioms TotalJets.mode
#print axioms TotalJets.wave
#print axioms TotalJets.mode_deriv
#print axioms TotalJets.Poly
#print axioms TotalJets.wave_injective
#print axioms TotalJets.wave_grid
#print axioms TotalJets.symbol_zero
#print axioms TotalJets.algebra_of_derivs
#print axioms TotalJets.applyPoly
#print axioms TotalJets.applyPoly_X
#print axioms TotalJets.applyPoly_C
#print axioms TotalJets.mode_poly
#print axioms TotalJets.mode_continuous
#print axioms TotalJets.mode_vanish
#print axioms TotalJets.torsion_free
#print axioms TotalJets.poly_injective
#print axioms TotalJets.cyclic_injective
#print axioms TotalJets.deriv_injective

end TotalJets
end
