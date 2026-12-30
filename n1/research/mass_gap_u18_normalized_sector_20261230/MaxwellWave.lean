import PhysicalSector.LinearRead
import PhysicalSector.RadialWave
import PhysicalSector.WaveProjection

/-! Project each complex two-form wave to one real colour. These are
actual smooth radial solutions of the equations used by freeNull. -/
noncomputable section
open LatticeGap
open scoped ContDiff
namespace PhysicalSector

variable {p : Fin 4 → ℂ} {F : Fin 4 → Fin 4 → ℂ}

theorem Polarized.real_solution (h : Polarized p F) (n : ℕ)
    (L : ℂ →L[ℝ] (Fin 3 → ℝ)) :
    ∃ B : Fin 4 → R4 → Fin 3 → ℝ, Maxwell B ∧
      ∀ i j x, partialD i (B j) x - partialD j (B i) x = L (F i j * wave p n x) := by
  obtain ⟨A,d,r,e⟩ := h.potential n
  let B := fun j x => L (A j x)
  have c (i j : Fin 4) (x : R4) :
      partialD i (B j) x - partialD j (B i) x = L (F i j * wave p n x) := by
    simp only [B, project_partial L (d _), ← map_sub, e]
  refine ⟨B, ⟨fun j => L.contDiff.comp (d j), fun x a => ?_, fun j x => ?_⟩, c⟩
  · have v : ∑ j, x j • B j x = 0 := by
      simp only [B, ← map_smul, ← map_sum, Complex.real_smul, r, map_zero]
    simpa [Finset.sum_apply] using congrFun v a
  have hd (i) : ContDiff ℝ ∞ (fun y => F i j * wave p n y) := contDiff_const.mul (wave_smooth _ _)
  simp only [c, project_partial L (hd _), ← map_sum,
    h.divergence, map_zero]

theorem Polarized.real_jet (h : Polarized p F) (n : ℕ) (a : Fin 3) (L : ℂ →L[ℝ] ℝ) :
    ∃ B : Fin 4 → R4 → Fin 3 → ℝ, Maxwell B ∧
      ∀ (ds : List (Fin 4)), ds.length ≤ n → ∀ i j b,
        gaugeJet B (.curv ds i j, b) =
          if b = a then (L (F i j * (ds.map p).prod) : ℂ) else 0 := by
  obtain ⟨B,hB,c⟩ := h.real_solution n (project_component a L)
  refine ⟨B, hB, fun ds hn i j b => ?_⟩
  let T := (MassLift.complexify.comp (project_component a L)).comp
    (F i j • ContinuousLinearMap.id ℝ ℂ)
  simp only [gaugeJet, c]
  change plainJet ds (fun x => T (wave p n x)) 0 b = _
  rw [wave_jet T p ds n hn]
  change ((project_component a L (F i j * (ds.map p).prod) b : ℝ) : ℂ) = _
  rw [project_component_apply]
  split <;> simp

#print axioms PhysicalSector.Polarized.real_solution
#print axioms PhysicalSector.Polarized.real_jet
end PhysicalSector
