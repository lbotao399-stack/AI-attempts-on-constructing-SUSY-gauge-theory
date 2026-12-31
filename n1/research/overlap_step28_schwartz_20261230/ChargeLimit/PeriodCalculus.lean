import ChargeLimit.PeriodShifts

/-! The mixed relation on letters and iterated numerical
checks of the shifted entries give the infinitesimal calculus. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace ChargeLimit.Heat.Period
open VacuumSign
open scoped InnerProductSpace
variable {D : Type} [AddCommGroup D] [Module ℂ D]
variable {G : Entries D} {M : ℕ → Entries D} {r : ℕ → D} {i : ℕ → ℕ}
variable {S : ℝ → Three → D → D} {q : Flux.Action D} {χ : Fin 3}

structure CalculusTest (M : ℕ → Entries D) (S : ℝ → Three → D → D)
    (q : Flux.Action D) (χ : Fin 3) : Prop where
  shifts : ShiftTest M S
  built : ∀ x, q.Built x
  commute : ∀ x, q.lower χ.castSucc (q.lower 3 x) = q.lower 3 (q.lower χ.castSucc x)
  time : ∀ t, 0 < t → ∀ x y, SlopeTest (fun n s => M n x (S s 0 y)) t
    (fun n => -M n x (S t 0 (q.lower 3 y)))
  space : ∀ k : Fin 3, ∀ t, 0 < t → ∀ x y r,
    SlopeTest (fun n => orbitEntry (M n) S t (spatialAxis k) x y) r
      (fun n => Complex.I * M n x (S t (r • spatialAxis k) (q.lower k.castSucc y)))

namespace ReadsGram
variable (a : ReadsGram M G)
include a

lemma clock_iff (t : ℝ) (x y : D) :
    SlopeTest (fun n s => M n x (S s 0 y)) t (fun n => -M n x (S t 0 (q.lower 3 y))) ↔
    HasDerivAt (fun s => G x (S s 0 y)) (-G x (S t 0 (q.lower 3 y))) t :=
  slope_iff (fun _ => a _ _) (a _ _).neg

lemma space_iff (k : Fin 3) (t : ℝ) (x y : D) (s : ℝ) :
    SlopeTest (fun n => orbitEntry (M n) S t (spatialAxis k) x y) s
      (fun n => Complex.I * M n x (S t (s • spatialAxis k) (q.lower k.castSucc y))) ↔
    HasDerivAt (orbitEntry G S t (spatialAxis k) x y)
      (Complex.I * G x (S t (s • spatialAxis k) (q.lower k.castSucc y))) s :=
  slope_iff (fun _ => a _ _) ((a _ _).const_mul _)

theorem calculus_iff (hg : Gram G) :
    CalculusTest M S q χ ↔ Gaps.Calculus G S q χ := by
  constructor
  · intro h
    exact ⟨hg,a.shifts_iff.mp h.shifts,h.built,h.commute,
      fun t ht x y => (a.clock_iff t x y).mp (h.time t ht x y),
      fun k t ht x y s => (a.space_iff k t x y s).mp (h.space k t ht x y s)⟩
  intro h
  exact ⟨a.shifts_iff.mpr h.shifts,h.built,h.commute,
    fun t ht x y => (a.clock_iff t x y).mpr (h.time t ht x y),
    fun k t ht x y s => (a.space_iff k t x y s).mpr (h.space k t ht x y s)⟩

end ReadsGram
end ChargeLimit.Heat.Period
