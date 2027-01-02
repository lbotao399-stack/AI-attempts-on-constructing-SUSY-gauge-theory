import ExactContacts.Contributions
import MagneticVacuum.Strict

/-!
# The marked integral on the original link space

All dependence on the coupling is through the original P density.
The weight times the undivided four-row sum is continuous, including
at the boundary of admissibility. No conditional gauge law enters.
-/

noncomputable section
open scoped ComplexOrder
open MeasureTheory LatticeGap LatticeGap.Xi XuGap.ActualFiniteSU2OverlapU01
open XuGap.OriginalMeasure.Occupied
namespace ExactContacts.Marked

variable {P : Programme} (X : Auxiliary P) (i N : ℕ) (f g : GoT.Test)

def density (U : Config (X.size N)) : ℂ :=
  (Magnetic.gaugeDensity (P.tr.β i N) U : ℂ) *
    gaussian (charge * Magnetic.overlap U) (weighted X N f * weighted X N g)

def total : ℝ := ∫ U, (density X i N f g U).re ∂linkMeasure (X.size N)

def event : Set (Config (X.size N)) :=
  {U | Magnetic.gaugeDensity (P.tr.β i N) U ≠ 0 ∧ hits X N f g (Magnetic.overlap U)}

theorem density_eq (U : Config (X.size N)) :
    (Magnetic.gaugeDensity (P.tr.β i N) U : ℂ) *
      Magnetic.berezin U 0 (smear X i N f U * smear X i N g U) =
      (((X.Z i N * P.tr.a N)^2 : ℝ) : ℂ) * density X i N f g U := by
  rw [LatticeDag.Exchange.magnetic_eq,majorana_zero,read_all,map_mul,read_smear,read_smear,
    smul_mul_smul_comm,map_smul,smul_eq_mul,density,Complex.ofReal_pow,Complex.ofReal_mul]
  ring

theorem density_continuous : Continuous (density X i N f g) := by
  let w := weighted X N f * weighted X N g
  have e (U : Config (X.size N)) :
      density X i N f g U = (Magnetic.gaugeDensity (P.tr.β i N) U : ℂ) *
        gaussian (LatticeDag.Periodic.extension U 0) w := by
    by_cases a : Magnetic.gaugeDensity (P.tr.β i N) U = 0
    · simp [density,a]
    rw [LatticeDag.Periodic.extension_eq a,majorana_zero]; rfl
  rw [funext e]
  exact (Complex.continuous_ofReal.comp (LatticeDag.Periodic.gaugeDensity_continuous _)).mul
    ((continuous_gaussian w).comp (LatticeDag.Periodic.extension_continuous 0))

theorem finite :
    Integrable (fun U => (density X i N f g U).re) (linkMeasure (X.size N)) := by
  letI : IsProbabilityMeasure (linkMeasure (X.size N)) := by unfold linkMeasure; infer_instance
  exact (Complex.continuous_re.comp (density_continuous X i N f g)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

variable {X f g} (t : Profiles X.d f g)
include t

theorem density_nonnegative (U : Config (X.size N)) : 0 ≤ density X i N f g U := by
  by_cases a : Magnetic.gaugeDensity (P.tr.β i N) U = 0
  · simp [density,a]
  exact mul_nonneg (Complex.nonneg_iff.mpr ⟨Recon.Flux.density_nonneg _ _,rfl⟩)
    (weighted_nonneg t a)

theorem density_ne (U : Config (X.size N)) :
    density X i N f g U ≠ 0 ↔ U ∈ event X i N f g := by
  rw [density,mul_ne_zero_iff,Complex.ofReal_ne_zero]
  exact and_congr_right fun h => weighted_iff t h

theorem event_iff (U : Config (X.size N)) :
    U ∈ event X i N f g ↔ 0 < (density X i N f g U).re := by
  rw [← density_ne i N t]
  have p := Complex.nonneg_iff.mp (density_nonnegative i N t U)
  exact ⟨fun a => p.1.lt_of_ne (fun b => a (Complex.ext b.symm p.2.symm)),
    fun a b => a.ne' (congrArg Complex.re b)⟩

theorem event_open : IsOpen (event X i N f g) := by
  have e := Set.ext (fun U => event_iff i N t U)
  exact e.symm ▸ isOpen_lt continuous_const (Complex.continuous_re.comp (density_continuous X i N f g))

theorem total_nonnegative : 0 ≤ total X i N f g :=
  integral_nonneg fun U => (Complex.nonneg_iff.mp (density_nonnegative i N t U)).1

theorem undivided :
    (∫ U, density X i N f g U ∂linkMeasure (X.size N)) = (total X i N f g : ℂ) := by
  refine (integral_congr_ae (.of_forall fun U => ?_)).trans (integral_ofReal (𝕜 := ℂ))
  exact Complex.ext rfl (Complex.nonneg_iff.mp (density_nonnegative i N t U)).2.symm

theorem integral_smear :
    (Magnetic.integral (P.tr.β i N) 0 fun U => smear X i N f U * smear X i N g U) =
      (((X.Z i N * P.tr.a N)^2 * total X i N f g : ℝ) : ℂ) := by
  unfold Magnetic.integral
  simp only [density_eq,MeasureTheory.integral_const_mul,undivided i N t,Complex.ofReal_mul]

end ExactContacts.Marked
