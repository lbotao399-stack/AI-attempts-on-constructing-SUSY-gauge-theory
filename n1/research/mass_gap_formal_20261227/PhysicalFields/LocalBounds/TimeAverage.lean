import LocalBounds.TimePoint

/-!
# Compact smoothing along the actual time axis

Both the original and the averaged field use the same translation
group, the same energy pieces and the same energy bounds.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose
open Continuum
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    (g : Generators m) (pos : ∀ x : D, 0 ≤ (⟪x,s.energy x⟫_ℂ).re)
    (A : Point s) (f : TimeTest)
local notation "OpH" => H →L[ℂ] H

def Compose.shiftedBlock (m : Motion s) (j k : ℕ) (x : Spacetime) :
    (OpH) →L[ℂ] (OpH) where
  toFun T := s.panel j * (m.tr (Chart.cap j k)).orbit T x * s.panel k
  map_add' T U := by simp only [Translations.orbit,mul_add,add_mul]
  map_smul' c T := by
    simp only [Translations.orbit,mul_smul_comm,smul_mul_assoc,RingHom.id_apply]
  cont := by unfold Translations.orbit; fun_prop

theorem Compose.translate_block (m : Motion s) (j k : ℕ) (x : Spacetime) (t u : ℝ) :
    shiftedBlock m j k ((Chart.line x).eval t)
      ((m.tr (Chart.cap j k)).orbit (A.block (Chart.cap j k)) (u • basis 0)) =
    (Chart.line x).matrix m A j k (u+t) := by
  have h : (Chart.line x).eval (u+t) = (Chart.line x).eval t + u • basis 0 := by
    change x + (u+t) • basis 0 = x + t • basis 0 + u • basis 0
    rw [add_smul,add_assoc,add_comm (u • basis 0)]
  rw [Chart.matrix,h]
  change s.panel j * (m.tr (Chart.cap j k)).orbit _ _ * s.panel k = _
  simp only [Translations.orbit,Translations.mulL,Translations.mulR,mul_assoc]

theorem Compose.time_average (hf : (∫ t, ‖f t‖) = 1) (mass : (∫ t, f t) = 1)
    (x : Spacetime) :
    TimeAverageOf (Temporal.atPoint g pos (timePoint g pos A f hf) x)
      (Temporal.atPoint g pos A x) f := by
  refine ⟨mass,rfl,?_⟩
  intro j k t
  let L := shiftedBlock m j k ((Chart.line x).eval t)
  change L ((timePoint g pos A f hf).block (Chart.cap j k)) =
    ∫ u, f u • (Chart.line x).matrix m A j k (u+t)
  rw [time_point_block g pos A f hf (Chart.cap_pos j k),
    ← L.integral_comp_comm (time_block_int A f m (Chart.cap j k))]
  apply integral_congr_ae
  filter_upwards with u
  rw [map_smul]
  exact congrArg (fun T : OpH => f u • T) (translate_block A m j k x t u)

theorem Compose.bump_mass_norm (b : ContDiffBump (0:ℝ)) (j : ℕ) :
    (∫ t, ‖timeDilate (timeBump b) (2^j) t‖) = 1 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_one,← timeBump_mass b j]
  apply integral_congr_ae
  filter_upwards with t
  rw [timeDilate_apply _ (by positivity)]
  change (↑‖(2:ℝ)^j • (b.normed volume (2^j*t) : ℂ)‖ : ℂ) =
    (2:ℝ)^j • (b.normed volume (2^j*t) : ℂ)
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (b.nonneg_normed (μ := volume) (2^j*t)),
    Real.norm_of_nonneg (by positivity : 0 ≤ (2:ℝ)^j),Complex.ofReal_mul,Complex.real_smul]

theorem Compose.dyadic_average (x : Spacetime) (b : ContDiffBump (0:ℝ)) (j : ℕ) :
    TimeAverageOf (Temporal.atPoint g pos
      (timePoint g pos A _ (bump_mass_norm b j)) x)
      (Temporal.atPoint g pos A x) (timeDilate (timeBump b) (2^j)) :=
  time_average g pos A _ (bump_mass_norm b j) (timeBump_mass b j) x

#print axioms XuGap.Compose.translate_block
#print axioms XuGap.Compose.time_average
#print axioms XuGap.Compose.bump_mass_norm
#print axioms XuGap.Compose.dyadic_average
end XuGap
