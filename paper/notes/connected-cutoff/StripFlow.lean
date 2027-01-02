import StripCenter
import TiltConnected

/-! # Simultaneous boundary interpolation at the physical time seam -/
namespace Paper.Reflection
open Occupied MeasureTheory
noncomputable section
variable {N : ℕ+}

def stripSites (N : ℕ+) : Finset (Lattice N) :=
  traceStrip N 3 (2 + ⌈3072 * Real.log (N.val:ℝ)^2⌉₊ * 2)

def stripSite (x : Lattice N) (U : GaugeField (N*2)) : ℝ :=
  traceSite (opposite N) (8 * Real.log (N.val:ℝ)^2) ⌈3072 * Real.log (N.val:ℝ)^2⌉₊ U x

def stripEnergy (U : GaugeField (N*2)) : ℝ := ∑ x ∈ stripSites N, stripSite x U

theorem stripSite_continuous (x : Lattice N) : Continuous (stripSite x) := by
  simpa only [traceSum,Finset.sum_singleton,stripSite] using!
    traceSum_continuous (opposite N) (8 * Real.log (N.val:ℝ)^2)
      ⌈3072 * Real.log (N.val:ℝ)^2⌉₊ {x}

theorem stripEnergy_continuous : Continuous (stripEnergy (N:=N)) :=
  continuous_finsetSum _ fun x _ => stripSite_continuous x

open YM.CF YM.CF.Lat in
theorem stripSite_local (x : Lattice N) {U V : GaugeField (N*2)}
    (h : YM.Lattice.Agrees (within x
      (2 + ⌈3072 * Real.log (N.val:ℝ)^2⌉₊ * 2)) (fermionLinks U) (fermionLinks V)) :
    stripSite x U = stripSite x V := traceSite_local _ _ _ _ h

variable (μ : Measure (GaugeField (N*2)))
def stripPath (t : ℝ) :=
  μ.withDensity fun U => ENNReal.ofReal (Real.exp (t * stripEnergy U))

instance stripPath_finite [IsFiniteMeasure μ] (t : ℝ) : IsFiniteMeasure (stripPath μ t) :=
  isFiniteMeasure_withDensity_ofReal
    (((continuous_const (y:=t)).mul stripEnergy_continuous).rexp.integrable_of_hasCompactSupport
      (μ:=μ) (HasCompactSupport.of_compactSpace _)).hasFiniteIntegral

theorem stripPath_zero : stripPath μ 0 = μ := by
  simp [stripPath]

theorem stripPath_one :
    stripPath μ 1 = stripLaw (opposite N) (8 * Real.log (N.val:ℝ)^2)
      ⌈3072 * Real.log (N.val:ℝ)^2⌉₊ μ := by
  simp only [stripPath,one_mul]
  rfl

theorem stripPath_ae (t : ℝ) (p : GaugeField (N*2) → Prop) :
    (∀ᵐ U ∂stripPath μ t, p U) ↔ ∀ᵐ U ∂μ, p U := by
  have hc : Continuous (fun U : GaugeField (N*2) => Real.exp (t * stripEnergy U)) :=
    ((continuous_const (y:=t)).mul (stripEnergy_continuous (N:=N))).rexp
  rw [stripPath,ae_withDensity_iff hc.measurable.ennreal_ofReal]
  constructor
  · intro h
    exact h.mono fun _ hx => hx (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  exact fun h => h.mono fun _ hx _ => hx

theorem stripPath_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : GaugeField (N*2) → E) (t : ℝ) :
    (∫ U, f U ∂stripPath μ t) = tiltedIntegral μ stripEnergy f t := by
  have hc : Continuous (fun U : GaugeField (N*2) => Real.exp (t * stripEnergy U)) :=
    ((continuous_const (y:=t)).mul (stripEnergy_continuous (N:=N))).rexp
  rw [stripPath,integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) f]
  apply integral_congr_ae
  exact ae_of_all _ fun _ => by simp [ENNReal.toReal_ofReal (Real.exp_pos _).le]

variable [IsFiniteMeasure μ] (h : ∀ᵐ U ∂μ, Regular (fermionLinks U))
include h

theorem stripPath_positive {m : ℝ} (hp : 0 < massPartition (opposite N) μ m) (t : ℝ) :
    0 < massPartition (opposite N) (stripPath μ t) m := by
  refine lt_of_le_of_ne (integral_nonneg fun _ => norm_nonneg _) (Ne.symm ?_)
  intro he
  have hr := (stripPath_ae μ t _).mpr h
  have ht := (integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _)
    (gluino_mass_integrable (opposite N) hr m).norm).mp he
  exact hp.ne' ((integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _)
    (gluino_mass_integrable (opposite N) h m).norm).mpr ((stripPath_ae μ t _).mp ht))

theorem stripPath_vacuum (hp : 0 < massPartition (opposite N) μ 0) (t : ℝ) :
    tiltedIntegral μ stripEnergy
      (fun U => amplitude (opposite N) (fermionLinks U) 1) t ≠ 0 := by
  rw [← stripPath_integral]
  change baseMoment (opposite N) (stripPath μ t) (fun _ => 1) ≠ 0
  rw [base_vacuum _ ((stripPath_ae μ t _).mpr h)]
  exact Complex.ofReal_ne_zero.mpr (stripPath_positive μ h hp t).ne'

end
end Paper.Reflection
