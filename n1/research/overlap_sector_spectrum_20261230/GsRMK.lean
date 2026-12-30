import GsFunctional

/-!
# Real Riesz representation and the complex integral identity
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState
namespace SectorSpectrum
variable {T : Theory}

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X]
    {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)}
    (g : S ≃⋆ₐ[ℂ] C(X,ℂ))

open scoped CompactlySupported

def law (T : Theory) {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)}
    (e : S ≃⋆ₐ[ℂ] C(X,ℂ)) : Measure X := RealRMK.rieszMeasure (real_positive e)

theorem regular : (law T g).Regular := by
  unfold law RealRMK.rieszMeasure
  infer_instance

theorem real_integral (f : C(X,ℝ)) :
    ∫ x, (f x : ℂ) ∂law T g = stateMap T g (embedReal f) := by
  let u : C_c(X,ℝ) := ⟨f,HasCompactSupport.of_compactSpace _⟩
  have r : ∫ x, f x ∂law T g = (stateMap T g (embedReal f)).re :=
    RealRMK.integral_rieszMeasure (real_positive g) u
  have e : star (embedReal f) = embedReal f :=
    ContinuousMap.ext fun x => Complex.conj_ofReal (f x)
  have h := state_star g (embedReal f)
  rw [e] at h
  rw [integral_complex_ofReal,r]
  exact Complex.ext rfl (Complex.conj_eq_iff_im.mp h.symm).symm

theorem complex_integral (f : C(X,ℂ)) :
    ∫ x, f x ∂law T g = stateMap T g f := by
  haveI : (law T g).Regular := regular g
  let u : C(X,ℝ) := ⟨fun x => (f x).re,by fun_prop⟩
  let v : C(X,ℝ) := ⟨fun x => (f x).im,by fun_prop⟩
  have e : embedReal u + Complex.I • embedReal v = f := by
    apply ContinuousMap.ext
    intro x
    change ((f x).re : ℂ) + Complex.I * ((f x).im : ℂ) = f x
    rw [mul_comm,Complex.re_add_im]
  have h : Integrable f (law T g) := f.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  calc
    _ = (∫ x, (u x : ℂ) ∂law T g) + (∫ x, (v x : ℂ) ∂law T g) * Complex.I :=
      (integral_coe_re_add_coe_im h).symm
    _ = _ := by
      rw [real_integral,real_integral,mul_comm,← smul_eq_mul,← map_smul,← map_add,e]

theorem readout (n : ‖(T.Ω : T.H)‖ = 1) : Readout T g (law T g) := by
  haveI := regular g
  have h (B : S) : ∫ x, g B x ∂law T g = ⟪(T.Ω : T.H),B.val (T.Ω : T.H)⟫_ℂ := by
    rw [complex_integral]
    change ⟪(T.Ω : T.H),(g.symm (g B)).val (T.Ω : T.H)⟫_ℂ = _
    rw [g.symm_apply_apply]
  refine ⟨regular g,⟨?_⟩,h⟩
  have r := h 1
  rw [map_one] at r
  change ∫ _ : X, (1 : ℂ) ∂law T g = ⟪(T.Ω : T.H),(T.Ω : T.H)⟫_ℂ at r
  rw [integral_const,inner_self_eq_norm_sq_to_K,n] at r
  have k : (law T g).real Set.univ = 1 := by simpa using congrArg Complex.re r
  have t := congrArg ENNReal.ofReal k
  rwa [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_one] at t

#print axioms SectorSpectrum.law
#print axioms SectorSpectrum.regular
#print axioms SectorSpectrum.real_integral
#print axioms SectorSpectrum.complex_integral
#print axioms SectorSpectrum.readout
end SectorSpectrum
