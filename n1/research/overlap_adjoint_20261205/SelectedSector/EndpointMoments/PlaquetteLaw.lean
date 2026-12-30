import SelectedSector.PlaquetteRange
import Recon.Proof.FluxNonneg
import XuGap.ActualU2OriginalDenominator

/-! Real measures at the right endpoint. The moments are
undivided. There is no reference law other than the prescribed
Haar measure with the corresponding ordered massless integral. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open LatticeGap LatticeDag.Energy ActualFiniteSU2OverlapU01 Recon.Partition
open ActualU1GaugeAdmissionU01 ActualU1GaugeContinuityU01

open LatticeDag.RealWords LatticeDag.Exchange Recon.Flux
open ActualU2DenominatorBridge

structure PlaquetteLaw (n : ℕ) where
  X : Config n → ℝ
  w : Config n → ℝ
  polynomial : Continuous X
  density : Continuous w
  positive : ∀ U, 0 ≤ w U
  range : ∀ U, w U ≠ 0 → 0 ≤ X U ∧ X U ≤ (n:ℝ)^4 / 4800

variable {n : ℕ} (g : Geometry) (β : ℝ)

def ordinaryLaw (hb : 0 ≤ β) : PlaquetteLaw g.n where
  X U := plaquetteDeficit (plaquette U)
  w U := ((gaugeDensity β U:ℂ)*vacuum U 0).re
  polynomial := deficit_continuous _ (fun x μ ν => plaquette_continuous x μ ν)
  density := Complex.continuous_re.comp (actual_vacuum_weighted_continuous β)
  positive := actualU2_original_vacuum_weight_re_nonneg ⟨g,1,one_pos,β,hb⟩
  range U h := by
    have hu : gaugeDensity β U ≠ 0 := fun e => h (by simp [e])
    exact deficit_range (p:=plaquette U) (fun x μ ν => ⟨_,plaquette_group_matrix U x μ ν⟩) hu

def magneticFaces {n : ℕ} [NeZero n] (U : Config n) (x : Site n) (μ ν : Fin 4) :=
  plaquette (Magnetic.lift U) (Magnetic.embed x) μ ν

def periodicLaw : PlaquetteLaw g.n where
  X U := plaquetteDeficit (magneticFaces U)
  w U := ((Magnetic.gaugeDensity β U:ℂ)*Magnetic.berezin U 0 1).re
  polynomial := deficit_continuous _ (fun x μ ν =>
    (plaquette_continuous (Magnetic.embed x) μ ν).comp LatticeDag.Periodic.lift_continuous)
  density := Complex.continuous_re.comp (LatticeDag.Periodic.berezin_continuous β 0 1)
  positive U := by
    rw [Complex.re_ofReal_mul]
    by_cases h : Magnetic.gaugeDensity β U = 0
    · simp [h]
    · exact mul_nonneg (density_nonneg _ _) (fluxSign_of fluxUnitary fluxBilinear g β U h)
  range U h := by
    have hu : Magnetic.gaugeDensity β U ≠ 0 := fun e => h (by simp [e])
    exact deficit_range (p:=magneticFaces U) (fun x μ ν =>
      ⟨_,plaquette_group_matrix (Magnetic.lift U) (Magnetic.embed x) μ ν⟩) hu

theorem periodic_weight_real (U : Config g.n) :
    (Magnetic.gaugeDensity β U:ℂ) * Magnetic.berezin U 0 1 =
      ((periodicLaw g β).w U : ℂ) := by
  refine Complex.ext rfl ?_
  change ((Magnetic.gaugeDensity β U:ℂ)*Magnetic.berezin U 0 1).im = 0
  by_cases h : Magnetic.gaugeDensity β U = 0
  · simp [h]
  · rw [Complex.im_ofReal_mul,magnetic_eq,berezinOf_real (magnetic_conj h 0) (one_mem _),mul_zero]

theorem ordinary_weight_real (hb : 0 ≤ β) (U : Config g.n) :
    (gaugeDensity β U:ℂ) * vacuum U 0 = ((ordinaryLaw g β hb).w U : ℂ) :=
  Complex.ext rfl (actualU2_original_vacuum_weight_im_zero ⟨g,1,one_pos,β,hb⟩ U)

variable (p : PlaquetteLaw n)

def PlaquetteLaw.moment (k : ℕ) : ℝ := ∫ U, p.X U^k * p.w U ∂linkMeasure n

theorem PlaquetteLaw.integral (f : ℝ → ℝ) (c : Continuous f) :
    Integrable (fun U => f (p.X U) * p.w U) (linkMeasure n) := by
  letI : IsFiniteMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  exact ((c.comp p.polynomial).mul p.density).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem PlaquetteLaw.moment_nonneg (k : ℕ) : 0 ≤ p.moment k := by
  apply integral_nonneg
  intro U
  by_cases h : p.w U = 0
  · simp [h]
  · exact mul_nonneg (pow_nonneg (p.range U h).1 _) (p.positive U)

theorem PlaquetteLaw.moment_zero : p.moment 0 = ∫ U, p.w U ∂linkMeasure n := by
  simp only [moment,pow_zero,one_mul]

theorem PlaquetteLaw.moment_cap (k : ℕ) :
    p.moment (k+1) ≤ ((n:ℝ)^4/4800) * p.moment k := by
  have c := p.integral (fun x => x^k) (by fun_prop)
  rw [moment,moment,←integral_const_mul]
  refine integral_mono (p.integral (fun x => x^(k+1)) (by fun_prop)) (c.const_mul _) ?_
  intro U
  change p.X U^(k+1)*p.w U ≤ _ * (p.X U^k * p.w U)
  by_cases h : p.w U = 0
  · simp [h]
  · obtain ⟨a,b⟩ := p.range U h
    rw [pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_right b (mul_nonneg (pow_nonneg a _) (p.positive U))

#print axioms XuGap.SelectedSector.PlaquetteLaw
#print axioms XuGap.SelectedSector.ordinaryLaw
#print axioms XuGap.SelectedSector.magneticFaces
#print axioms XuGap.SelectedSector.periodicLaw
#print axioms XuGap.SelectedSector.periodic_weight_real
#print axioms XuGap.SelectedSector.ordinary_weight_real
#print axioms XuGap.SelectedSector.PlaquetteLaw.moment
#print axioms XuGap.SelectedSector.PlaquetteLaw.integral
#print axioms XuGap.SelectedSector.PlaquetteLaw.moment_nonneg
#print axioms XuGap.SelectedSector.PlaquetteLaw.moment_zero
#print axioms XuGap.SelectedSector.PlaquetteLaw.moment_cap
end XuGap.SelectedSector
