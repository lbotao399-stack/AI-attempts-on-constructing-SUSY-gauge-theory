import LocalBounds.TranslationStar

/-!
# Four measurable coordinates from positive integer windows

At a character for which some window has value one, the momentum
coordinates stabilize exactly. Where all windows vanish the compressed
coordinates vanish as well. No choice of a first active window is needed.
-/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
open Compose Spectral
open Continuum (Motion Generators Sector)

set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4300

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}

variable (g : Generators m) (χ : motionAlgebra m →⋆ₐ[ℂ] ℂ)

def Compose.charAxis (i : Fin 4) :=
  limUnder atTop fun n : ℕ => (χ (momentumOp g n i)).re

def Compose.charFour := Spectral.split (charAxis g χ)

theorem Compose.window_value (n : ℕ) :
    χ (windowOp m n) = 0 ∨ χ (windowOp m n) = 1 := by
  have h : χ (windowOp m n) * (χ (windowOp m n) - 1) = 0 := by
    rw [mul_sub,← map_mul,window_idem,mul_one,sub_self]
  exact (mul_eq_zero.mp h).imp_right sub_eq_zero.mp

theorem Compose.char_stable {n : ℕ} (hn : χ (windowOp m n) = 1) (i : Fin 4) :
    ∀ᶠ k in atTop, χ (momentumOp g k i) = χ (momentumOp g n i) := by
  filter_upwards [eventually_ge_atTop n] with k hk
  rw [← momentum_window g hk i,map_mul,hn,mul_one]

theorem Compose.char_null {n : ℕ} (hn : χ (windowOp m n) = 0) (i : Fin 4) :
    χ (momentumOp g n i) = 0 := by
  have h := congrArg χ (momentum_window g (n := n) le_rfl i)
  rw [map_mul,hn,mul_zero] at h
  exact h.symm

theorem Compose.axis_limit (i : Fin 4) :
    Tendsto (fun n => (χ (momentumOp g n i)).re) atTop (𝓝 (charAxis g χ i)) := by
  suffices ∃ c : ℂ, ∀ᶠ n in atTop, χ (momentumOp g n i) = c by
    obtain ⟨c,hc⟩ := this
    have h : Tendsto (fun n => (χ (momentumOp g n i)).re) atTop (𝓝 c.re) :=
      tendsto_const_nhds.congr' (hc.mono fun _ e => congrArg Complex.re e.symm)
    unfold charAxis
    rwa [h.limUnder_eq]
  by_cases h : ∃ n, χ (windowOp m n) = 1
  · obtain ⟨n,hn⟩ := h
    exact ⟨_,char_stable g χ hn i⟩
  · exact ⟨0,Eventually.of_forall fun n =>
      char_null g χ ((window_value χ n).resolve_right (fun e => h ⟨n,e⟩)) i⟩

theorem Compose.axis_real (n : ℕ) (i : Fin 4) :
    ((χ (momentumOp g n i)).re:ℂ) = χ (momentumOp g n i) := by
  apply Complex.conj_eq_iff_re.mp
  rw [← Complex.star_def,← map_star,momentum_star]

theorem Compose.axis_active {n : ℕ} (hn : χ (windowOp m n) = 1) (i : Fin 4) :
    (charAxis g χ i:ℂ) = χ (momentumOp g n i) := by
  have h : Tendsto (fun k => (χ (momentumOp g k i)).re) atTop
      (𝓝 (χ (momentumOp g n i)).re) :=
    tendsto_const_nhds.congr' ((char_stable g χ hn i).mono fun _ e => congrArg Complex.re e.symm)
  unfold charAxis
  rw [h.limUnder_eq,axis_real]

theorem Compose.axis_window (n : ℕ) (i : Fin 4) :
    χ (momentumOp g n i) = χ (windowOp m n) * (charAxis g χ i:ℂ) := by
  rcases window_value χ n with h|h
  · rw [h,zero_mul,char_null g χ h]
  · rw [h,one_mul,axis_active g χ h]

theorem Compose.char_measurable {Y : Type*} [MeasurableSpace Y]
    (f : Y → (motionAlgebra m →⋆ₐ[ℂ] ℂ)) (hf : ∀ a, Measurable (fun y => f y a)) :
    Measurable (fun y => charFour g (f y)) := by
  apply Spectral.split.continuous.measurable.comp
  apply measurable_pi_lambda
  intro i
  apply measurable_of_tendsto_metrizable
    (f := fun n y => (f y (momentumOp g n i)).re)
    (fun n => Complex.continuous_re.measurable.comp (hf _))
  exact tendsto_pi_nhds.mpr fun y => axis_limit g (f y) i

#print axioms XuGap.Compose.window_value
#print axioms XuGap.Compose.char_stable
#print axioms XuGap.Compose.char_null
#print axioms XuGap.Compose.axis_limit
#print axioms XuGap.Compose.axis_real
#print axioms XuGap.Compose.axis_active
#print axioms XuGap.Compose.axis_window
#print axioms XuGap.Compose.char_measurable
end XuGap
