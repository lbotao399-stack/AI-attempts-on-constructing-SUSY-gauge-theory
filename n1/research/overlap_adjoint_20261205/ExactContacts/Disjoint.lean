import ExactContacts.NativeVacuum
import ExactContacts.NativeResponse

/-!
# The denominator and the physical marked word live on disjoint sectors

The assertion holds for the signed integrands on all configurations.
It uses the chiral selection rule on the very same overlap operator.
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory

theorem vacuum_rank (e : Even n) {β : ℝ} {U : Config n}
    (a : twistedGauge β U * emptyRead U ≠ 0) :
    Module.finrank ℂ (LinearMap.ker (Magnetic.overlap U).mulVecLin) = 0 := by
  have t := (mul_ne_zero_iff.mp a).1
  rw [gauge_eq] at t
  refine exact_count (l := []) (magnetic_gw t) (by simp [Pure]) ?_
  rw [stack_nil,gaussian_empty,← overlap_eq,← periodic_pfaffian e (mul_ne_zero_iff.mp a).1,
    empty_real,Complex.ofReal_ne_zero]
  exact (mul_ne_zero_iff.mp a).2

variable {P : Programme} {X : Auxiliary P} {f g : GoT.Test} (i N : ℕ)

theorem event_rank {U : Config (X.size N)} (a : U ∈ event X i N f g) :
    Module.finrank ℂ (LinearMap.ker (Magnetic.overlap U).mulVecLin) = 4 := by
  obtain ⟨_,_,_,_,_,_,b⟩ := a.2
  exact b.1

theorem vacuum_killed {U : Config (X.size N)} (a : U ∈ event X i N f g) :
    twistedGauge (P.tr.β i N) U * emptyRead U = 0 := by
  by_contra v
  have q := event_rank i N a
  rw [vacuum_rank (X.lattice N).even v] at q
  exact (by decide : (0:ℕ) ≠ 4) q

theorem no_density_on_vacuum (F : Config (X.size N) → ℝ) :
    (∫ U in event X i N f g,
      F U * (twistedGauge (P.tr.β i N) U * emptyRead U) ∂linkMeasure (X.size N)) = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun _ u => by rw [vacuum_killed i N u,mul_zero]

theorem mark_on_event (t : Profiles X.d f g) :
    (∫ U in event X i N f g, (density X i N f g U).re ∂linkMeasure (X.size N)) = total X i N f g :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun U u => by
    rw [not_ne_iff.mp (mt (density_ne i N t U).mp u),Complex.zero_re]

theorem zero_intersection (t : Profiles X.d f g) (U : Config (X.size N)) :
    twistedGauge (P.tr.β i N) U * emptyRead U * (density X i N f g U).re = 0 := by
  by_cases h : density X i N f g U = 0
  · rw [h,Complex.zero_re,mul_zero]
  rw [vacuum_killed i N ((density_ne i N t U).mp h),zero_mul]

end ExactContacts.Marked
