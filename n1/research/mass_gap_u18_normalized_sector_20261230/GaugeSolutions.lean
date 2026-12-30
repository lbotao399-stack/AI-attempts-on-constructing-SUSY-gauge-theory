import LatticeDag.Symmetry

/-! Real radial Maxwell solutions and complex solutions of the literal
four-component equation of the overlap regulator. -/
noncomputable section
open LatticeGap LatticeDag.Symmetry XuGap.ActualFiniteSU2OverlapU01
open scoped ContDiff
namespace PhysicalSector

structure Maxwell (A : Fin 4 → R4 → Fin 3 → ℝ) : Prop where
  smooth : ∀ μ, ContDiff ℝ ∞ (A μ)
  radial : ∀ x a, ∑ μ, x μ * A μ x a = 0
  eq : ∀ ν x, ∑ μ, partialD μ (fun y => partialD μ (A ν) y - partialD ν (A μ) y) x = 0

structure Weyl (u : Fin 4 → R4 → Fin 3 → ℂ) : Prop where
  smooth : ∀ α, ContDiff ℝ ∞ (u α)
  eq : ∀ α x, ∑ μ, ∑ β, gammaSpin μ α β • partialD μ (u β) x = 0

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : Fin 4 → R4 → Fin 3 → ℝ}

theorem smooth_partial {f : R4 → E} (hf : ContDiff ℝ ∞ f) (μ : Fin 4) :
    ContDiff ℝ ∞ (partialD μ f) :=
  (hf.fderiv_right (m := ∞) (by norm_num)).clm_apply contDiff_const

theorem add_partial {f g : R4 → E} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (μ : Fin 4) :
    partialD μ (f + g) = partialD μ f + partialD μ g := by
  funext x
  unfold partialD
  rw [show f + g = (fun y => f y + g y) by rfl, fderiv_add ((hf.differentiable (by norm_num)) x) ((hg.differentiable (by norm_num)) x)]
  rfl

theorem real_partial {f : R4 → E} (hf : ContDiff ℝ ∞ f) (t : ℝ) (μ : Fin 4) :
    partialD μ (t • f) = t • partialD μ f := by
  funext x
  unfold partialD
  rw [show t • f = (fun y => t • f y) by rfl, fderiv_const_smul ((hf.differentiable (by norm_num)) x)]
  rfl

theorem Maxwell.zero : Maxwell 0 := by
  constructor
  · exact fun _ => contDiff_const
  · simp
  · simp [partialD]

theorem Maxwell.smul (ha : Maxwell A) (t : ℝ) : Maxwell (t • A) := by
  refine ⟨fun μ => (ha.smooth μ).const_smul t, fun x a => ?_, fun ν x => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    simp_rw [mul_left_comm _ t, ← Finset.mul_sum, ha.radial, mul_zero]
  simp only [Pi.smul_apply, real_partial (ha.smooth _)]
  have e (μ : Fin 4) :
      partialD μ (fun y => t • partialD μ (A ν) y - t • partialD ν (A μ) y) =
        t • partialD μ (fun y => partialD μ (A ν) y - partialD ν (A μ) y) := by
    simp_rw [← smul_sub]
    exact real_partial ((smooth_partial (ha.smooth ν) μ).sub (smooth_partial (ha.smooth μ) ν)) t μ
  simp only [e, Pi.smul_apply, ← Finset.smul_sum, ha.eq, smul_zero]

theorem Maxwell.add (ha : Maxwell A) (hb : Maxwell B) : Maxwell (A + B) := by
  refine ⟨fun μ => (ha.smooth μ).add (hb.smooth μ), fun x a => ?_, fun ν x => ?_⟩
  · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ha.radial, hb.radial, add_zero]
  have e (μ : Fin 4) :
      partialD μ (fun y => (partialD μ (A ν) y + partialD μ (B ν) y) -
        (partialD ν (A μ) y + partialD ν (B μ) y)) =
      partialD μ (fun y => partialD μ (A ν) y - partialD ν (A μ) y) +
        partialD μ (fun y => partialD μ (B ν) y - partialD ν (B μ) y) := by
    simp_rw [add_sub_add_comm]
    exact add_partial ((smooth_partial (ha.smooth ν) μ).sub (smooth_partial (ha.smooth μ) ν))
      ((smooth_partial (hb.smooth ν) μ).sub (smooth_partial (hb.smooth μ) ν)) μ
  simp only [Pi.add_apply, add_partial (ha.smooth _) (hb.smooth _), e, Finset.sum_add_distrib,
    ha.eq, hb.eq, add_zero]

theorem free_gauge {Φ : Smooth} (hf : Φ.Free) : Maxwell Φ.A := ⟨Φ.A_smooth, hf.radial, hf.maxwell⟩

def onShell (A : Fin 4 → R4 → Fin 3 → ℝ) (hA : Maxwell A) {n : ℕ}
    (u : Fin n → Fin 4 → R4 → Fin 3 → ℂ) (hu : ∀ i, Weyl (u i)) : Smooth :=
  ⟨A, hA.smooth, n, u, fun i => (hu i).smooth⟩

theorem onShell_free (hA : Maxwell A) {n : ℕ}
    {u : Fin n → Fin 4 → R4 → Fin 3 → ℂ} (hu : ∀ i, Weyl (u i)) :
    (onShell A hA u hu).Free := ⟨hA.radial, hA.eq, fun i => (hu i).eq⟩

#print axioms PhysicalSector.Maxwell
#print axioms PhysicalSector.Weyl
#print axioms PhysicalSector.smooth_partial
#print axioms PhysicalSector.add_partial
#print axioms PhysicalSector.real_partial
#print axioms PhysicalSector.Maxwell.zero
#print axioms PhysicalSector.Maxwell.smul
#print axioms PhysicalSector.Maxwell.add
#print axioms PhysicalSector.free_gauge
#print axioms PhysicalSector.onShell
#print axioms PhysicalSector.onShell_free
end PhysicalSector
