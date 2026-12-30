import PhysicalSector.LinearRead
import PhysicalSector.WaveProjection

/-! Weyl waves with one colour, using the fixed regulator matrices. -/
noncomputable section
open LatticeGap XuGap.ActualFiniteSU2OverlapU01
open scoped ContDiff
namespace PhysicalSector

theorem weyl_wave (p v : Fin 4 → ℂ)
    (e : ∀ α, ∑ i, ∑ β, gammaSpin i α β * (v β * p i) = 0)
    (n : ℕ) (a : Fin 3) :
    ∃ u : Fin 4 → R4 → Fin 3 → ℂ, Weyl u ∧
      ∀ (ds : List (Fin 4)), ds.length ≤ n → ∀ α b,
        weylJet u (.gluino ds α, b) = if b = a then v α * (ds.map p).prod else 0 := by
  refine ⟨fun β x => complex_component a (v β) (wave p n x),
    ⟨fun β => (complex_component a (v β)).contDiff.comp (wave_smooth p n), fun α x => ?_⟩,
    fun ds hn α b => ?_⟩
  · funext b
    cases n with
    | zero => simp [wave_base, partialD]
    | succ n =>
      simp only [project_partial (complex_component a _) (wave_smooth _ _), wave_derivative,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, complex_component_apply, Pi.zero_apply]
      by_cases hb : b = a
      · simp only [if_pos hb, ← mul_assoc, ← Finset.sum_mul]
        have z := congrArg (fun z : ℂ => z * wave p n x) (e α)
        simpa only [← mul_assoc, ← Finset.sum_mul, zero_mul] using z
      simp [hb]
  simp only [weylJet, wave_jet _ p ds n hn, complex_component_apply]

#print axioms PhysicalSector.weyl_wave
end PhysicalSector
